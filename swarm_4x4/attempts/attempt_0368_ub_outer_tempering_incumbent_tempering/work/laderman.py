"""Check an integer Laderman tensor and embed it in a classical 4x4 trace."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import random
import sys
from synth import canonical, packed_decoder, synthesize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob("attempt_0097*/work"))))
from exact_alloc import (SSAOp, SSAProgram, addr_cost, canonicalize_ssa,
                         decompile_semantics, emit_ir_from_ssa,
                         extract_liveness_and_cliques, parse_ir_to_ssa,
                         solve_tier_exact, verify_and_score_ir)

# Signed row-major, one-based indices in each 3x3 input matrix.
FORMS = [
    ((1,2,3,-4,-5,-8,-9),(5,)),
    ((1,-4),(-2,5)),
    ((5,),(-1,2,4,-5,-6,-7,9)),
    ((-1,4,5),(1,-2,5)),
    ((4,5),(-1,2)),
    ((1,),(1,)),
    ((-1,7,8),(1,-3,6)),
    ((-1,7),(3,-6)),
    ((7,8),(-1,3)),
    ((1,2,3,-5,-6,-7,-8),(6,)),
    ((8,),(-1,3,4,-5,-6,-7,8)),
    ((-3,8,9),(5,7,-8)),
    ((3,-9),(5,-8)),
    ((3,),(7,)),
    ((8,9),(-7,8)),
    ((-3,5,6),(6,7,-9)),
    ((3,-6),(6,-9)),
    ((5,6),(-7,9)),
    ((2,),(4,)),
    ((6,),(8,)),
    ((4,),(3,)),
    ((7,),(2,)),
    ((9,),(9,)),
]


def reconstruction():
    pairs = list(product(range(9), repeat=2))
    expected = [{(3*i+k, 3*k+j) for k in range(3)}
                for i,j in product(range(3), repeat=2)]
    columns = [{(abs(a)-1,abs(b)-1): 1 if a*b>0 else -1
                for a,b in product(left,right)} for left,right in FORMS]
    rows = [[Fraction(c.get(pair,0)) for c in columns]
            + [Fraction(pair in cell) for cell in expected] for pair in pairs]
    for col in range(len(columns)):
        pivot = next(i for i in range(col,len(rows)) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        top = rows[col]
        rows[col] = top = [x/top[col] for x in top]
        for i, row in enumerate(rows):
            if i != col and row[col]:
                rows[i] = [x-row[col]*y for x,y in zip(row,top)]
    assert not any(map(any,rows[len(columns):])), [(i, [(j,x) for j,x in enumerate(r) if x]) for i,r in enumerate(rows[len(columns):]) if any(r)]
    decode = [[(col,rows[col][len(columns)+i]) for col in range(len(columns))
               if rows[col][len(columns)+i]] for i in range(9)]
    for cell, terms in zip(expected,decode):
        assert all(c in (-1,1) for _,c in terms)
        assert all(sum(c*columns[col].get(pair,0) for col,c in terms) ==
                   (pair in cell) for pair in pairs)
    return decode


BASE, PHYS = parse_ir_to_ssa((HERE / "control.ir").read_text())
SEM = decompile_semantics(BASE)
_, BIRTH, END, _, _, _ = extract_liveness_and_cliques(BASE)
VERSIONS = defaultdict(list)
for value, tag in SEM.items():
    if tag[0] != "C":
        VERSIONS[tag].append(value)
LEAVES = {(SEM[op.dest][1], SEM[op.dest][2].bit_length()-1): op.dest
          for op in BASE.ops if op.code == "mul"}
DECODE = reconstruction()


def build(rows, cols, inners, *, factored=True, placement="first",
          routing="live", reduction="arrival", cse=True, compact=None):
    cells = [4*i+j for i,j in product(rows,cols)]
    anchors = [[BIRTH[LEAVES[cell,k]] for k in inners] for cell in cells]
    old = [(2*BIRTH[op.dest],op) for op in BASE.ops]
    core = {}
    next_id = 32 + len(old)

    def emit(at, code, *srcs):
        nonlocal next_id
        dest = next_id
        next_id += 1
        core[dest] = (at,SSAOp(code,dest,srcs))
        return dest

    def supply(tag, at):
        candidates = [v for v in VERSIONS[tag] if BIRTH[v]*2 < at]
        def priority(v):
            cheapness = addr_cost(PHYS[v])
            if routing == "home":
                return (v >= 32, cheapness, -BIRTH[v])
            if routing == "latest":
                return (-BIRTH[v], cheapness)
            return (END[v]*2 < at, cheapness, -BIRTH[v])
        return min(candidates, key=priority)

    def mapped(side, index):
        i,j = divmod(abs(index)-1,3)
        if side == 0:
            return (1 if index>0 else -1, ("A",rows[i],inners[j]))
        return (1 if index>0 else -1, ("B",inners[i],cols[j]))

    # First plan the form DAG. Bind individual input reads to physical SSA replicas
    # when walking this DAG backwards from the earliest product that needs each form.
    atom_id = lambda tag: ("atom",tag)
    recipes = {}
    known = [set(),set()]

    def form(side, terms):
        key = frozenset(mapped(side,t) for t in terms)
        sign = 1 if min(key,key=lambda item:item[1])[0]>0 else -1
        key = frozenset((a*sign,t) for a,t in key)
        return ensure(side,key), sign

    def ensure(side, key):
        if len(key)==1:
            (sign,tag), = key
            assert sign == 1
            return atom_id(tag)
        node = ("form",key)
        if node in recipes:
            return node
        options = [part for part in known[side] if part < key] if factored else []
        # Prefer a shared signed subform. Otherwise start from a positive atom.
        if options:
            prefix = max(options,key=lambda f:(len(f),sorted(f)))
            value = ensure(side,prefix)
        else:
            positive = min(item for item in key if item[0]>0)
            prefix = frozenset([positive])
            value = atom_id(positive[1])
        for s,tag in sorted(key-prefix, key=lambda term:(-term[0],term[1])):
            prefix = prefix | {(s,tag)}
            new = ("form",prefix)
            if new not in recipes:
                recipes[new] = ("add" if s>0 else "sub",value,atom_id(tag))
            value = new
            if cse:
                known[side].add(prefix)
        return value

    def optimized_form(side, terms):
        key, sign = canonical(terms)
        def translate(subset):
            if len(subset)==1:
                return atom_id(mapped(side,subset[0])[1])
            node = ("form",side,subset)
            if node not in recipes:
                left,right,sign = compact[side][subset]
                recipes[node] = ("add" if sign>0 else "sub",translate(left),translate(right))
            return node
        return translate(key), sign

    operands = {}
    for _,i,side in sorted((len(FORMS[i][side]),i,side)
                           for i,side in product(range(23),range(2))):
        operands[i,side] = (optimized_form if compact else form)(side,FORMS[i][side])

    def product_time(i):
        by_output = [sorted(t) for t,eq in zip(anchors,DECODE)
                     if any(k==i for k,_ in eq)]
        if placement == "first":
            return 2*min(t[0] for t in by_output)+1
        if placement == "middle":
            return 2*min(t[1] for t in by_output)+1
        if placement == "last":
            return 2*min(t[2] for t in by_output)+1
        if placement == "after":
            return 2*max(t[2] for t in anchors)+1
        if placement == "incidence":
            a,b = FORMS[i]
            points = [BIRTH[LEAVES[4*rows[u]+cols[v],inners[k]]]
                      for u,k,v in product(range(3), repeat=3)
                      if any(abs(t)==3*u+k+1 for t in a)
                      and any(abs(t)==3*k+v+1 for t in b)]
            return 2*min(points or [t[1] for t in by_output])+1
        raise ValueError(placement)

    def materialize(node, at):
        if node[0]=="atom":
            return supply(node[1], at)
        if node not in captures:
            code,left,right = recipes[node]
            captures[node] = emit(at, code,materialize(left,at),materialize(right,at))
        return captures[node]

    captures = {}
    products = {}
    for at,i in sorted((product_time(i),i) for i in range(23)):
        left,ls = operands[i,0]
        right,rs = operands[i,1]
        products[i] = (emit(at,"mul",materialize(left,at),materialize(right,at)),
                       ls*rs,at)

    removed = {LEAVES[cell,k] for cell,k in product(cells,inners)}
    removed.update(op.dest for op in BASE.ops
                   if op.code=="add" and SEM[op.dest][1] in cells)
    outputs = list(BASE.outputs)
    spare_inner, = set(range(4))-set(inners)
    decoded = {i+1: entry for i,entry in products.items()}

    def optimized_decode(key):
        if len(key)==1:
            return decoded[key[0]]
        if key not in decoded:
            left,right,sign = compact[2][key]
            lv,ls,lt = optimized_decode(left)
            rv,rs,rt = optimized_decode(right)
            at = max(lt,rt)+1
            decoded[key] = (emit(at,"add" if ls==rs*sign else "sub",lv,rv),ls,at)
        return decoded[key]

    for cell, equation in zip(cells,DECODE):
        fringe = LEAVES[cell,spare_inner]
        if compact:
            # All formal Laderman decode coefficients are positive. The unique
            # fringe leaf is kept outside the shared decoder DAG.
            assert all(c==1 for _,c in equation)
            core_value, sign, at = optimized_decode(tuple(i+1 for i,_ in equation))
            outputs[cell] = emit(max(at,2*BIRTH[fringe])+1,
                                 "add" if sign>0 else "sub",fringe,core_value)
            continue
        terms = [(v,int(c)*s,t) for i,c in equation for v,s,t in [products[i]]]
        terms.append((fringe,1,2*BIRTH[fringe]))
        if reduction == "arrival":
            terms.sort(key=lambda x:(x[2],-x[1]))
        elif reduction == "fringe":
            terms = [terms[-1]]+terms[:-1]
        else:
            terms.sort(key=lambda x:(-x[1],x[2]))
        pos = next(i for i,(_,s,_) in enumerate(terms) if s==1)
        value, _, at = terms.pop(pos)
        for src,sign,time in terms:
            at = max(at,time)+1
            value = emit(at,"add" if sign>0 else "sub",value,src)
        outputs[cell] = value

    ordered = [op for _,op in sorted(
        [(t,op) for t,op in old if op.dest not in removed]+list(core.values()),
        key=lambda x:(x[0],x[1].dest))]
    seen = set(range(32))
    for op in ordered:
        assert seen.issuperset(op.srcs), op
        seen.add(op.dest)
    live = set(outputs)
    alive = []
    for op in reversed(ordered):
        if op.dest in live:
            alive.append(op)
            live.update(op.srcs)
    return canonicalize_ssa(SSAProgram(list(reversed(alive)),tuple(outputs)))


def run(mode):
    compact = None
    if mode in ("compact","packed"):
        decoder = packed_decoder if mode == "packed" else synthesize
        results = (synthesize([left for left,_ in FORMS]),
                   synthesize([right for _,right in FORMS]),
                   decoder([tuple(i+1 for i,_ in eq) for eq in DECODE]))
        compact, proofs = zip(*results)
        print("DAG optimum status, dual bound, and witness size",proofs,flush=True)
    if mode == "probe":
        cases = [((0,1,2),)*3 + (True,"first","live","arrival",True)]
    else:
        indexes = list(combinations(range(4),3))
        policies = list(product((True,False), ("first","middle","last","after","incidence"),
                                ("live","latest","home"), ("arrival","fringe","positive"),
                                (True,)))
        rng = random.Random(368)
        if mode in ("sweep","compact","packed"):
            cases = [(*ix,*policy) for ix in product(indexes, repeat=3)
                     for policy in [policies[0],policies[36],policies[54],
                                    rng.choice(policies),rng.choice(policies)]]
        else:
            cases = [(*ix,*policy) for ix in product(permutations((0,1,2)),repeat=3)
                     for policy in [policies[0],rng.choice(policies)]]
        rng.shuffle(cases)
    best = float("inf")
    for n, case in enumerate(cases,1):
        r,c,k,shared,timing,routing,reduction,cse = case
        prog = build(r,c,k,factored=shared,placement=timing,routing=routing,
                     reduction=reduction,cse=cse,compact=compact)
        assignment, score, exact = solve_tier_exact(prog,time_limit=2)
        if assignment is not None and score < best:
            best = score
            ir = emit_ir_from_ssa(prog,assignment)
            assert verify_and_score_ir(ir)==score
            (HERE / f"{mode}-best.ir").write_text(ir)
            (HERE / f"{mode}-best.txt").write_text(repr(case)+"\n")
            print("best",n,score,exact,case,Counter(op.code for op in prog.ops),flush=True)
        print("trial",n,score,exact,case,flush=True)
    print("final",len(cases),best,flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode",choices=("probe","sweep","permute","compact","packed"))
    run(parser.parse_args().mode)
