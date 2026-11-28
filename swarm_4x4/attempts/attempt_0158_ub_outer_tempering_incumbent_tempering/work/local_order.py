"""Jointly move local surroundings by sampling topological orders at tile cuts."""
from tile import *
from search import parse_ir_to_ssa, addr_cost
from collections import Counter
import time
import math

def sample(ops, lo, hi, rng):
    inside=ops[lo:hi]
    ids={o.dest for o in inside}
    remaining={o.dest:set(o.srcs)&ids for o in inside}
    priority={o.dest:i+rng.uniform(-len(inside),len(inside)) for i,o in enumerate(inside)}
    permutation=[]
    pending=inside.copy()
    while pending:
        op=min((o for o in pending if not remaining[o.dest]),key=lambda o:priority[o.dest])
        permutation.append(op)
        pending.remove(op)
        for deps in remaining.values():
            deps.discard(op.dest)
    return ops[:lo]+permutation+ops[hi:]

def run(tile_index,path,seed,seconds):
    start=time.monotonic()
    rng=random.Random(seed)
    prog,physical=parse_ir_to_ssa(Path(path).read_text())
    outputs=prog.outputs
    refs={outputs[sem[r][1]] for r in tiles[tile_index][3]}
    for op in reversed(prog.ops):
        if op.dest in refs:
            refs.update(op.srcs)
    counts=Counter()
    seen={}
    orig=best=verify_and_score_ir(Path(path).read_text())
    best_ops=prog.ops
    while time.monotonic()-start<seconds:
        current=best_ops
        value=best
        for step in range(100):
            if time.monotonic()-start>=seconds:
                break
            target=[i for i,o in enumerate(current) if o.dest in refs]
            center=rng.choice(target)
            lo=max(0,center-rng.randint(1,4))
            hi=min(len(current),center+rng.choice([2,3,4,5,7,10]))
            q=sample(current,lo,hi,rng)
            if q==current:
                continue
            canonical=canonicalize_ssa(SSAProgram(q,outputs))
            key=tuple(canonical.ops)
            saved=seen.get(key)
            if saved is None:
                ir,score,exact=measure(canonical,limit=.35)
                seen[key]=score
                counts['scored']+=1
                counts['exact']+=exact
            else:
                ir,score=None,saved
            if ir and score<best:
                best,best_ops=score,q
                counts['improved']+=1
                Path(f'work/local{seed}.ir').write_text(ir)
                print('best',best,exact,(lo,hi),dict(counts),flush=True)
            temp=1.9*(.08**(step/99))
            if score<=value or rng.random()<math.exp((value-score)/temp):
                current,value=q,score
    print('done',orig,best,dict(counts),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]))
