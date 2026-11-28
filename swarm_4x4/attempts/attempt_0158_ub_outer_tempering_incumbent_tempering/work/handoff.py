"""Exhaustively slide a tile product and its first accumulator consumer together."""
from tile import *
from search import parse_ir_to_ssa
from collections import Counter
import time

def within(prog,tile_index,radius):
    tile=tiles[tile_index]
    affected={prog.outputs[sem[r][1]] for r in tile[3]}
    for op in reversed(prog.ops):
        if op.dest in affected:
            affected.update(op.srcs)
    ops=prog.ops
    for i,product in enumerate(ops):
        if product.code!='mul' or product.dest not in affected:
            continue
        j=next(k for k,o in enumerate(ops) if product.dest in o.srcs)
        consumer=ops[j]
        if consumer.code not in ('add','sub'):
            continue
        core=ops[:i]+ops[i+1:j]+ops[j+1:]
        positions={o.dest:k for k,o in enumerate(core)}
        p_floor=max(i-radius,1+max(positions.get(s,-1) for s in product.srcs))
        p_ceil=min(i+radius,len(core),next((k for k,o in enumerate(core) if product.dest in o.srcs),len(core)))
        c_floor=max(j-1-radius,1+max(positions.get(s,-1) for s in consumer.srcs if s!=product.dest))
        c_ceil=min(j-1+radius,next((k for k,o in enumerate(core) if consumer.dest in o.srcs),len(core)))
        for a in range(p_floor,p_ceil+1):
            for b in range(max(a,c_floor),c_ceil+1):
                if (a,b)==(i,j-1):
                    continue
                changed=core[:a]+[product]+core[a:b]+[consumer]+core[b:]
                yield (i,j,a,b),canonicalize_ssa(SSAProgram(changed,prog.outputs))

def run(tile_index,path,seed,seconds):
    start=time.monotonic()
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    orig=best=verify_and_score_ir(Path(path).read_text())
    rng=random.Random(seed)
    counts=Counter()
    seen=set()
    for radius in (4,7,10):
        choices=list(within(prog,tile_index,radius))
        rng.shuffle(choices)
        for label,trial in choices:
            if time.monotonic()-start>=seconds:
                print('done',orig,best,dict(counts),flush=True)
                return
            key=tuple(trial.ops),trial.outputs
            if key in seen:
                continue
            seen.add(key)
            counts['tested']+=1
            ir,cost,exact=measure(trial,cutoff=best,limit=.4)
            if ir and cost<best:
                prog,best=trial,cost
                counts['improved']+=1
                Path(f'work/handoff{seed}.ir').write_text(ir)
                print('best',best,exact,label,dict(counts),flush=True)
    print('done',orig,best,dict(counts),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]))
