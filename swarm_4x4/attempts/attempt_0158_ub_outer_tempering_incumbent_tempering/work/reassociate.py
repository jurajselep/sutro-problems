"""Retime alternative equal-cost addition chains from the existing tile cut."""
from tile import *
from search import parse_ir_to_ssa, solve_tier_exact
from collections import Counter
import time

def operand_chains(prog):
    linear = {v: {v: 1} for v in range(32)}
    by_value = {}
    for op in prog.ops:
        if not all(s in linear for s in op.srcs) or op.code == 'mul':
            continue
        value = Counter(linear[op.srcs[0]])
        if op.code == 'sub':
            value.subtract(linear[op.srcs[1]])
        elif op.code == 'add':
            value.update(linear[op.srcs[1]])
        linear[op.dest] = {v:c for v,c in value.items() if c}
        by_value.setdefault(tuple(sorted(linear[op.dest].items())), []).append(op.dest)
    defs = {op.dest: op for op in prog.ops}
    result = []
    for op in prog.ops:
        terms = linear.get(op.dest,{})
        if len(terms)!=3:
            continue
        # A three-term form may instead be built from the other shared
        # two-term form in the Winograd addition chain.
        residual_variants = []
        for residual, coefficient in terms.items():
            remaining = dict(terms)
            del remaining[residual]
            for factor in (1,-1):
                signature = tuple(sorted((v,factor*c) for v,c in remaining.items()))
                for bridge in by_value.get(signature,[]):
                    if bridge in op.srcs:
                        continue
                    for alias in [residual,*by_value.get(((residual,1),),[])]:
                        if factor==1:
                            new = SSAOp('add' if coefficient==1 else 'sub',op.dest,(bridge,alias))
                        elif coefficient==1:
                            new = SSAOp('sub',op.dest,(alias,bridge))
                        else:
                            continue
                        residual_variants.append(new)
        result.append((op, residual_variants))
    return result

def insertions(ops, op):
    loc = {o.dest:i for i,o in enumerate(ops)}
    lo = max(loc.get(s,-1) for s in op.srcs) + 1
    hi = next((i for i,o in enumerate(ops) if op.dest in o.srcs),len(ops))
    for i in range(lo,hi+1):
        yield ops[:i]+[op]+ops[i:]

def run(path, seed, duration):
    rng = random.Random(seed)
    start=time.monotonic()
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    shapes = operand_chains(prog)
    outputs=prog.outputs
    print('chain alternatives',shapes,flush=True)
    best=verify_and_score_ir(Path(path).read_text())
    baseline=best
    best_ops=prog.ops
    tested=set()
    stats=Counter()

    def evaluate(ops, name):
        nonlocal best,best_ops
        canonical=canonicalize_ssa(SSAProgram(ops,outputs))
        signature=tuple(canonical.ops),canonical.outputs
        if signature in tested:
            return
        tested.add(signature)
        stats[name]+=1
        ir,cost,exact=measure(canonical,cutoff=best,limit=.4)
        if ir and cost<best:
            best,best_ops=cost,ops
            Path(f'work/chain{seed}.ir').write_text(ir)
            print('best',cost,exact,name,dict(stats),flush=True)

    for changes in it.product(*[[old,*variants] for old,variants in shapes]):
        if all(change==old for (old,_),change in zip(shapes,changes)):
            continue
        selected=[change for (old,_),change in zip(shapes,changes) if old!=change]
        removed={o.dest for o in selected}
        common=[op for op in prog.ops if op.dest not in removed]
        traces=[common]
        for op in selected:
            traces=[q for p in traces for q in insertions(p,op)]
        rng.shuffle(traces)
        for ops in traces[:1500]:
            if time.monotonic()-start>=duration:
                print('done',best,baseline,dict(stats),flush=True)
                return
            evaluate(ops,'alternate chains')
    print('done',best,baseline,dict(stats),flush=True)

if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]))
