"""Compile local adjoint product streams and regenerate copies via the joint route solver."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
import random
from time import monotonic
from types import SimpleNamespace

from coupled import BASE, PHYS, PRODUCTS, SUMS, SEM, key, ea, solve, W

ROOT = dict(enumerate(range(32)))
COORDS = {}
for op in BASE.ops:
    if op.code == "copy":
        ROOT[op.dest] = ROOT[op.srcs[0]]
    elif op.code == "mul":
        c,mask = SEM[op.dest][1:]
        i,j = divmod(c,4)
        COORDS[i,mask.bit_length()-1,j] = op

PAIRS = list(combinations(range(4),2))


def compile_box(leg, rows, inner, cols, reverse_product_order, normalize):
    roles = (rows,inner,cols)
    swaps = (0,1) if leg == "B" else (1,2)
    order = {o.dest:index for index,o in enumerate(BASE.ops)}
    slots = sorted(product(*roles),key=lambda p: order[COORDS[p].dest])
    replacement = {}
    for old_slot,original in zip(slots,reversed(slots) if reverse_product_order else slots):
        p = list(original)
        a,b = swaps
        p[a] = roles[a][roles[b].index(original[b])]
        p[b] = roles[b][roles[a].index(original[a])]
        replacement[COORDS[old_slot].dest] = COORDS[tuple(p)]
    routed = {}
    staged = dict(enumerate(range(32)))
    for op in BASE.ops:
        if op.code == "copy":
            staged[ROOT[op.dest]]=op.dest
        if op.code == "mul":
            new = replacement.get(op.dest,op)
            if new is not op:
                new = ea.SSAOp("mul",new.dest,tuple(staged[ROOT[v]] for v in new.srcs))
            routed[op.dest] = new
    sums = {}
    if normalize:
        arrival = {v.dest:order[slot] for slot,v in routed.items()}
        for i,j in product(rows,cols):
            c = 4*i+j
            p = sorted((o.dest for o in PRODUCTS[c]),key=arrival.__getitem__)
            a,b,d = (o.dest for o in SUMS[c])
            for dest, sources in [(a,(p[0],p[1])),(b,(a,p[2])),(d,(b,p[3]))]:
                sums[dest]=ea.SSAOp("add",dest,sources)
    ready=set(range(32))
    out=[]
    delayed=[]
    for old in BASE.ops:
        op=routed.get(old.dest,sums.get(old.dest,old))
        if all(v in ready for v in op.srcs):
            out.append(op)
            ready.add(op.dest)
        elif op.code=="add":
            delayed.append(op)
        else:
            raise AssertionError(op)
        keep=[]
        for pending in delayed:
            if all(v in ready for v in pending.srcs):
                out.append(pending)
                ready.add(pending.dest)
            else:
                keep.append(pending)
        delayed=keep
    assert not delayed
    canon = ea.canonicalize_ssa(ea.SSAProgram(out,BASE.outputs))
    # Recover per-value seed tiers after canonicalizing and dropping dead copies.
    wanted=set(BASE.outputs)
    kept=[]
    for op in reversed(out):
        if op.dest in wanted:
            kept.append(op.dest)
            wanted.update(op.srcs)
    original_ids=range(32)
    phys={i:PHYS[v] for i,v in enumerate(list(original_ids)+kept[::-1])}
    assert len(phys)==32+len(canon.ops)
    ea.decompile_semantics(canon)
    return canon,phys


def run(seconds, review=False):
    rng=random.Random(661)
    start=monotonic()
    options=list(product(("A","B"),PAIRS,PAIRS,PAIRS,(False,True),(False,True)))
    rng.shuffle(options)
    if review:
        options=options[120:140]
    seen=set()
    count=Counter()
    lower=10000
    best=10000
    args=SimpleNamespace(slots="all",quadratic=True,seconds=3,mip=.7,tag="adjoint",quiet=True)
    if review:
        args.seconds=8
        args.mip=1
    for row in options:
        if monotonic()-start>seconds:
            break
        pg,phys=compile_box(*row)
        fingerprint=key(pg.ops)
        if fingerprint in seen:
            count["repeated"]+=1
            continue
        seen.add(fingerprint)
        count["distinct"]+=1
        # Produce a canonically checked representative for the family.
        if not review and count["distinct"] <= 32:
            assignment,cost,exact=ea.solve_tier_exact(pg,cutoff=None if best==10000 else best,
                                                      max_tier=8,time_limit=.6)
            if assignment and cost<best:
                ir=ea.emit_ir_from_ssa(pg,assignment)
                assert ea.verify_and_score_ir(ir)==cost
                count["canonical_checks"]+=1
                best=cost
                (W/"adjoint-representative.ir").write_text(ir)
                print(json.dumps(dict(pilot=row,cost=cost,exact=exact)),flush=True)
        st={}
        solve(args,pg,phys,stats=st)
        floor=st.get("bound",0)
        lower=min(lower,floor)
        count["excluded" if floor>663 else "unresolved"]+=1
        if review:
            print(json.dumps(dict(box=row,stats=st)),flush=True)
        if "cost" in st:
            print(json.dumps(dict(witness=row,**st)),flush=True)
            count["colored_witnesses"]+=1
            if st["cost"]<664:
                break
        if len(seen)%20==0:
            print(json.dumps(dict(seconds=monotonic()-start,min_bound=lower,counts=count)),flush=True)
    print(json.dumps(dict(final=True,seconds=monotonic()-start,min_bound=lower,counts=count,
                          best_fixed_route=best)),flush=True)


if __name__=="__main__":
    import sys
    run(float(sys.argv[1]),len(sys.argv)>2)
