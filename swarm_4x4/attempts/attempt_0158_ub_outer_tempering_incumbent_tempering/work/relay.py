"""Enumerate two-stage tile-input routes with a direct-read remainder."""
from restage import *
from dataclasses import dataclass

def replans(prog,v,rng):
    group={v}
    for op in prog.ops:
        if op.code=='copy' and op.srcs[0] in group:
            group.add(op.dest)
    core=[o for o in prog.ops if o.dest not in group]
    reads=[(i,j) for i,o in enumerate(core) for j,s in enumerate(o.srcs) if s in group]
    candidate_routes=[r for r in it.product(range(3),repeat=len(reads))
                      if 1 in r and 2 in r and r.index(1)<r.index(2)]
    rng.shuffle(candidate_routes)
    fresh=max(o.dest for o in prog.ops)+1
    for routes in candidate_routes:
        cut1=reads[routes.index(1)][0]
        cut2=reads[routes.index(2)][0]
        for advance1,advance2,source in ((0,0,v),(0,0,fresh),(1,0,fresh),(0,1,fresh),(2,0,v)):
            a,b=cut1-advance1,cut2-advance2
            if a<0 or b<0 or (source==fresh and a>b):
                continue
            rewritten=core.copy()
            for (step,slot),route in zip(reads,routes):
                op=rewritten[step]
                operands=list(op.srcs)
                operands[slot]=(v,fresh,fresh+1)[route]
                rewritten[step]=SSAOp(op.code,op.dest,tuple(operands))
            for cut,op in sorted(((a,SSAOp('copy',fresh,(v,))),
                                  (b,SSAOp('copy',fresh+1,(source,)))),
                                 key=lambda item:(item[0],item[1].dest),reverse=True):
                rewritten.insert(cut,op)
            yield canonicalize_ssa(SSAProgram(rewritten,prog.outputs))

def run(idx,path,seed,seconds):
    start=time.monotonic()
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    orig=best=verify_and_score_ir(Path(path).read_text())
    rows,inner,cols,_=tiles[idx]
    inputs=[4*i+k for i,k in it.product(rows,inner)]+[16+4*k+j for k,j in it.product(inner,cols)]
    rng=random.Random(seed)
    rng.shuffle(inputs)
    count=Counter()
    seen=set()
    for v in inputs:
        for trial in replans(prog,v,rng):
            if time.monotonic()-start>=seconds:
                print('done',orig,best,dict(count),flush=True)
                return
            key=tuple(trial.ops),trial.outputs
            if key in seen:
                continue
            seen.add(key)
            count['tested']+=1
            ir,cost,exact=measure(trial,cutoff=best,limit=.4)
            if ir and cost<best:
                prog,best=trial,cost
                count['improved']+=1
                Path(f'work/relay{seed}.ir').write_text(ir)
                print('best',best,exact,v,dict(count),flush=True)
    print('done',orig,best,dict(count),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]))
