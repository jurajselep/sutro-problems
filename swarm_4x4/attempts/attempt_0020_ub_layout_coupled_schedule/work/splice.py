"""Permute row, column, and reduction indices after a legal cut; globally reroute inputs."""
import concurrent.futures
import hashlib
import itertools
import json
import random
import sys
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryFile

from search import HERE, ROOT, ea, solve

def splice(seed, cut, ip, kp, jp):
    pg,_=ea.parse_ir_to_ssa(seed)
    sem=ea.decompile_semantics(pg)
    def permute(s):
        if s[0]=='A':return ('A',ip[s[1]],kp[s[2]])
        if s[0]=='B':return ('B',kp[s[1]],jp[s[2]])
        _,cell,mask=s
        return ('C',4*ip[cell//4]+jp[cell%4],sum(1<<kp[k] for k in range(4) if mask&(1<<k)))
    lookup={s:v for v,s in sem.items() if v<32}
    for o in pg.ops[:cut]: lookup[sem[o.dest]]=o.dest
    newops=list(pg.ops[:cut])
    for o in pg.ops[cut:]:
        try:
            src=tuple(s if s>=32+cut else lookup[permute(sem[s])] for s in o.srcs)
        except KeyError: return
        newops.append(ea.SSAOp(o.code,o.dest,src))
        lookup[permute(sem[o.dest])]=o.dest
    try: outs=tuple(lookup['C',c,15] for c in range(16))
    except KeyError: return
    out=ea.canonicalize_ssa(ea.SSAProgram(newops,outs))
    if not ea.verify_classical_ssa(out): return
    return out

def run(job):
    i,cut,ip,kp,jp=job
    seed=(ROOT/'swarm_4x4/BEST/best_4x4.ir').read_text()
    pg=splice(seed,cut,ip,kp,jp)
    if pg is None: return
    from scipy.optimize import linprog
    linprog([1],bounds=[(0,1)],options={'threads':1})
    assign,score,exact=ea.solve_tier_exact(pg,time_limit=.4)
    if assign is None: return
    ir=ea.emit_ir_from_ssa(pg,assign)
    real=ea.verify_and_score_ir(ir)
    assert real==score
    out=HERE/('splice_%03d.ir'%i)
    rec=dict(trial=i,cut=cut,rows=ip,reduction=kp,columns=jp,initial=score,initial_exact=exact)
    with TemporaryFile(mode='w+') as log:
        solve(ir,out,True,7,log,target=666)
        log.seek(0); rows=[json.loads(l) for l in log]
    rec['model_plans']=rows[0]['total_plans']
    rec['dual_lower_bound']=max((r['full_relaxation_lower_bound'] for r in rows if 'full_relaxation_lower_bound' in r),default=None)
    rec['result']=rows[-1].get('verified_score',rows[-1].get('result',rows[-1].get('mip_status',rows[-1].get('lp_status'))))
    return rec

if __name__=='__main__':
    total=int(sys.argv[1]); workers=int(sys.argv[2])
    rng=random.Random(200020)
    # Test actual schedule cuts where reshuffled remaining panels may use ready partials.
    ident=tuple(range(4)); perms=list(itertools.permutations(ident))
    jobs=[]
    for i in range(total):
        cut=rng.choice([26,27,31,34,35,36,55,60,64,65,69,70,80,90,95,100,101,102,104])
        rp=ident
        if cut<70 and i%5==0:rp=(0,1,3,2)
        k=ident if i%3==0 else rng.choice(perms)
        j=ident if i%3==1 else rng.choice(perms)
        jobs.append((i,cut,rp,k,j))
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool, (HERE/'splice.jsonl').open('w') as f:
        futures=[pool.submit(run,j) for j in jobs]
        for a in concurrent.futures.as_completed(futures):
            r=a.result()
            if r:
                print(json.dumps(r),file=f,flush=True)
                if isinstance(r['result'],int): print('witness',r,flush=True)
