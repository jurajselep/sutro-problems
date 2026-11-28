import os
import sys
from collections import Counter
from pathlib import Path
import subprocess
import warnings
import numpy as np
from dual import ea, solve, SCALE
warnings.filterwarnings('ignore',message='Unrecognized options')
W=Path(__file__).resolve().parent

def run(path, trials, seed, keep):
    pg,addresses=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(pg)
    order=list(range(len(pg.ops)))
    _,prices,_=solve(pg,order)
    duals=[prices]
    # Neutral adjacent swaps produce alternative prices, remapped by event.
    rng=np.random.default_rng(seed)
    for k in rng.permutation(len(order)-1):
        if pg.ops[k].dest in pg.ops[k+1].srcs:
            continue
        order[k],order[k+1]=order[k+1],order[k]
        _,p,l=solve(pg,order)
        if l.fun<=668:
            rows=np.diff(p,axis=0)
            rows[[k+1,k+2]]=rows[[k+2,k+1]]
            duals.append(np.vstack([np.zeros((1,8),dtype=int),np.cumsum(rows,axis=0)]))
        order[k],order[k+1]=order[k+1],order[k]
        if len(duals)==7:
            break
    with (W/f'packets{seed}.in').open('w') as f:
        print(len(pg.ops),len(duals),file=f)
        roots={i:i for i in range(32)}
        for o in pg.ops:
            s=sem[o.dest]
            roots[o.dest]=roots[o.srcs[0]] if o.code=='copy' else -1
            print(*o.srcs,*([-1] if len(o.srcs)==1 else []),s[1] if s[0]=='C' else -1,s[2] if s[0]=='C' else 0,roots[o.dest],file=f)
        print(*pg.outputs,file=f)
        for p in duals:
            np.savetxt(f,np.diff(p,axis=0),fmt='%d')
    out=W/f'packets{seed}.pool'
    with out.open('w') as f:
        subprocess.run([str(W/'packets'),str(W/f'packets{seed}.in'),str(trials),str(keep),str(seed)],check=True,stdout=f)
    seen=set()
    best=1000
    best_arithmetic=set()
    counts=Counter()
    for line in sorted(out.read_text().splitlines(),key=lambda s:int(s.split()[1])):
        mode,rank,*vals=map(int,line.split())
        vals,outs=vals[:-16],vals[-16:]
        ops=[]
        for i,a,b in zip(vals[::3],vals[1::3],vals[2::3]):
            code=pg.ops[i].code if i<len(pg.ops) else 'copy'
            ops.append(ea.SSAOp(code,i+32,(a,b) if b>=0 else (a,)))
        p=ea.canonicalize_ssa(ea.SSAProgram(ops,tuple(outs)))
        key=tuple((o.code,*sorted(o.srcs)) for o in p.ops),p.outputs
        if key in seen:continue
        seen.add(key)
        assn,cost,exact=ea.solve_tier_exact(p,max_tier=8,cutoff=667,time_limit=.35)
        counts[(mode,cost)]+=1
        if assn:
            ir=ea.emit_ir_from_ssa(p,assn)
            assert ea.verify_and_score_ir(ir)==cost
            if cost<best:
                best=cost
                print('BEST',cost,'rank',rank/SCALE,'mode',mode,'trace',len(seen),'exact',exact,flush=True)
                (W/f'packets{seed}.ir').write_text(ir)
            if cost<=665:
                sem=ea.decompile_semantics(p)
                ar=tuple(sem[o.dest] for o in p.ops if o.code!='copy')
                if ar not in best_arithmetic:
                    best_arithmetic.add(ar)
                    (W/f'tie{seed}_{len(best_arithmetic)}.ir').write_text(ir)
            if cost<665:
                break
        if len(seen)%100==0:
            print('progress',len(seen),'rank',rank/SCALE,'counts',dict(counts),flush=True)
    print('FINAL',len(seen),best,dict(counts),flush=True)

if __name__=='__main__':
    run(Path(sys.argv[1]),*map(int,sys.argv[2:]))
