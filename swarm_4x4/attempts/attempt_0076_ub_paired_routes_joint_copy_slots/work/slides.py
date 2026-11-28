from scan import *
import subprocess
import random
from collections import defaultdict
import time

if __name__=='__main__':
    rng=random.Random(76)
    inputs=sorted(W.glob('*665.ir'))
    rng.shuffle(inputs)
    seeds=[W/'twin.ir',W/'frozen.ir',*inputs[:22]]
    start=time.monotonic()
    selected=[]
    seen=set()
    alloc=opt=0
    best=999
    for i,path in enumerate(seeds):
        pack(path)
        with (W/f'slide{i}.log').open('w') as log:
            out=subprocess.check_output([str(W/'replicas'),str(W/(path.stem+'.in')),
                                         str(W/'robust.duals'),'0','665000','76','4'],stderr=log,text=True)
        pg,_=ea.parse_ir_to_ssa(path.read_text())
        cases=[]
        for line in out.splitlines():
            rank,p=unpack(line,pg.outputs)
            sig=tuple((o.code,tuple(sorted(o.srcs))) for o in p.ops),p.outputs
            if sig in seen: continue
            seen.add(sig)
            cases.append((rank,p))
        print('screen',i,path.name,len(cases),(W/f'slide{i}.log').read_text().strip().replace('\n',' / '),flush=True)
        cases.sort(key=lambda c:(c[0]+135*sum(a.code!=b.code or sorted(a.srcs)!=sorted(b.srcs) for a,b in zip(pg.ops,c[1].ops)),rng.random()))
        capped=[case for case in cases if case[0]<=664000]
        for rank,p in cases[:90]+capped[:80]:
            sol,cost,exact=ea.solve_tier_exact(p,max_tier=8,time_limit=0.8)
            alloc+=bool(sol)
            opt+=bool(sol) and exact
            print('allocation',i,rank,cost,exact,bool(sol),flush=True)
            if sol and cost<=best:
                ir=ea.emit_ir_from_ssa(p,sol)
                assert ea.verify_and_score_ir(ir)==cost
                if cost<best or cost<=665:
                    (W/f'slide{i}_allocation{alloc}_{cost}.ir').write_text(ir)
                best=min(cost,best)
                if best<665:
                    break
        if best<665:
            break
    print('complete',alloc,'optimal',opt,'best',best,'seconds',time.monotonic()-start,flush=True)
