"""Combine changes in relative order and operand edges from two exact ties."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import heapq
import sys
from dual import ea

W=Path(__file__).resolve().parent
def stable(path):
    p,_=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(p)
    ids={i:('input',i,0) for i in range(32)}
    counts=Counter()
    for o in p.ops:
        t,c,m=sem[o.dest]
        if o.code=='mul':
            id=('mul',c,m)
        else:
            key=('add',c) if o.code=='add' else ('copy',t,c,m)
            counts[key]+=1
            id=(*key,counts[key])
        ids[o.dest]=id
    return [(ids[o.dest],tuple(sorted(ids[v] for v in o.srcs))) for o in p.ops],tuple(ids[v] for v in p.outputs)

def run(basefile,files):
    base,outs=stable(basefile)
    ids=[v for v,_ in base]
    n=len(ids)
    index={v:i for i,v in enumerate(ids)}
    reference=[s for _,s in base]
    tracks=[]
    for f in files:
        trace,o=stable(f)
        if set(v for v,_ in trace)!=set(ids) or o!=outs:continue
        edges={index[v]:s for v,s in trace if s!=reference[index[v]]}
        order=[index[v] for v,_ in trace]
        positions={v:i for i,v in enumerate(order)}
        inversions=frozenset((j,i) for i in range(n) for j in range(i+1,n) if positions[j]<positions[i])
        if inversions or edges:tracks.append((inversions,edges,f.name))
    print('tracks',len(tracks),flush=True)
    counts=Counter()
    best=1000
    seen=set()
    completed=0
    candidates=[]
    for (ra,sa,fa),(rb,sb,fb) in combinations(tracks,2):
        if any(s!=sb[v] for v,s in sa.items() if v in sb):continue
        routes=[(sa|sb).get(i,s) for i,s in enumerate(reference)]
        inv=ra|rb
        if inv in (ra,rb) and (sa|sb) in (sa,sb):continue
        indeg=[i for i in range(n)]
        for j,i in inv:
            indeg[j]-=1;indeg[i]+=1
        if len(set(indeg))!=n:continue
        dests=sorted(range(n),key=indeg.__getitem__)
        if any(indeg[j]>=indeg[i] for j,i in inv):continue
        if any(s in index and indeg[index[s]]>=indeg[i] for i,r in enumerate(routes) for s in r):continue
        key=tuple(dests),tuple(routes)
        if key in seen:continue
        seen.add(key)
        candidates.append((abs(len(inv)-4),len(sa)+len(sb),len(candidates),dests,routes,fa,fb))
    print('candidates',len(candidates),flush=True)
    ar_seen=set()
    for _,_,_,dests,routes,fa,fb in sorted(candidates):
        num={('input',i,0):i for i in range(32)}
        ops=[]
        for j in dests:
            v=ids[j]
            num[v]=len(ops)+32
            ops.append(ea.SSAOp(v[0],num[v],tuple(num[s] for s in routes[j])))
        q=ea.SSAProgram(ops,tuple(num[v] for v in outs))
        a,c,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=667,time_limit=.3)
        completed+=1;counts[c]+=1
        if a:
            ir=ea.emit_ir_from_ssa(q,a)
            assert ea.verify_and_score_ir(ir)==c
            if c<best:
                best=c
                (W/'compose.ir').write_text(ir)
                print('BEST',c,exact,fa,fb,flush=True)
            if c<=665:
                qs=ea.decompile_semantics(q)
                k=tuple(qs[o.dest] for o in q.ops if o.code!='copy')
                if k not in ar_seen:
                    ar_seen.add(k)
                    (W/f'composetie_{len(ar_seen)}.ir').write_text(ir)
            if c<665:break
        if completed%200==0:print('progress',completed,best,dict(counts),flush=True)
    print('FINAL',completed,best,dict(counts),flush=True)
if __name__=='__main__':
    run(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))
