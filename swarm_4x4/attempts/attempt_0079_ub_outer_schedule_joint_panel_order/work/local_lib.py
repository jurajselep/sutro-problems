"""Enumerate tight two-output packet displacements with a tree or route edit."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import heapq
import random
import sys
import numpy as np
from dual import ea, solve

W=Path(__file__).resolve().parent
def order_ops(ops, priorities, outs):
    nodes={o.dest:o for o in ops}
    wanted=set()
    todo=list(outs)
    while todo:
        v=todo.pop()
        if v<32 or v in wanted:continue
        wanted.add(v)
        todo.extend(nodes[v].srcs)
    ready=[]
    kids={v:[] for v in wanted}
    deg={}
    for v in wanted:
        parents=[s for s in nodes[v].srcs if s>=32]
        deg[v]=len(parents)
        for s in parents:kids[s].append(v)
        if not parents:heapq.heappush(ready,(priorities[v],v))
    out=[]
    while ready:
        _,v=heapq.heappop(ready)
        out.append(nodes[v])
        for d in kids[v]:
            deg[d]-=1
            if not deg[d]:heapq.heappush(ready,(priorities[d],d))
    assert len(out)==len(wanted)
    return out

def run(source,seed,sector):
    pg, addresses=ea.parse_ir_to_ssa(source.read_text())
    sem=ea.decompile_semantics(pg)
    _,pref,_=solve(pg,range(len(pg.ops)))
    base=list(pg.ops)
    prods={c:[] for c in range(16)}
    adds={c:[] for c in range(16)}
    routes={v:[v] for v in range(32)}
    root={v:v for v in range(32)}
    users={}
    for o in base:
        for s in o.srcs:users.setdefault(s,[]).append(o.dest)
        if o.code=='copy':
            root[o.dest]=r=root[o.srcs[0]]
            routes[r].append(o.dest)
        else:
            dic=prods if o.code=='mul' else adds
            dic[sem[o.dest][1]].append(o.dest)
    mutations={}
    for c in range(16):
        repl=[]
        for a in adds[c]:
            x,y=base[a-32].srcs
            for v,w in [(x,y),(y,x)]:
                if v not in adds[c]:continue
                h,k=base[v-32].srcs
                for left,right in [(h,k),(k,h)]:
                    repl.append(((v,(left,w)),(a,(v,right))))
        mutations[c]=repl
    windows=[]
    for c,d in combinations(range(16),2):
        for x,y in product(prods[c],prods[d]):
            if abs(x-y)<=10 and ((min(x,y)>=105)==(sector==0)):
                windows.append((c,d,x,y))
    rng=random.Random(seed)
    rng.shuffle(windows)
    seen=set()
    counts=Counter()
    best=1000
    ordinal=0
    arithmetic=set()
    shortlist=[]
    for c,d,x,y in windows:
        variants=[]
        for z in (x,y):
            for j,s in enumerate(base[z-32].srcs):
                for alt in routes[root[s]]:
                    if alt!=s:
                        variants.append(('redirect',z,j,alt))
                if sector==0:
                    for pick in [0,1,2,3]:
                        variants.append(('fork',z,j,pick))
        for c1 in [c,d]:
            for rep in mutations[c1]:
                variants.append(('tree',rep))
        edits=[(a,b) for a,b in product(range(-2,3),repeat=2) if a or b]
        edits.extend([(y-x,x-y),(y-x,-1),(1,x-y)])
        rng.shuffle(variants)
        for variant in variants:
            samples=rng.sample(edits,8)
            if variant[0]=='tree':
                samples.extend([(0,1),(1,0),(-1,0),(0,-1)])
            for dx,dy in samples:
                p={v:16*v for v in range(32+len(base)+1)}
                ops=base.copy()
                p[x]+=16*dx+1
                p[y]+=16*dy-1
                if variant[0]=='tree':
                    for v,src in variant[1]:
                        ops[v-32]=ea.SSAOp('add',v,src)
                        p[v]=max(p[s] for s in src)+1
                elif variant[0]=='redirect':
                    _,z,j,alt=variant
                    old=ops[z-32]
                    src=list(old.srcs);src[j]=alt
                    ops[z-32]=ea.SSAOp('mul',z,tuple(src))
                    if alt>=32 and p[alt]>p[z] and (dx+dy)%2:
                        p[alt]=p[z]-1
                else:
                    _,z,j,pick=variant
                    old=ops[z-32]
                    r=root[old.srcs[j]]
                    fresh=32+len(base)
                    base_src=old.srcs[j] if pick!=3 else r
                    p[fresh]=p[z]-1
                    ops.append(ea.SSAOp('copy',fresh,(base_src,)))
                    targets={z}
                    if pick in (1,2):
                        targets.update(v for v in users[old.srcs[j]] if v!=z and ops[v-32].code=='mul'
                                       and 0<p[v]-p[z]<= (16*8 if pick==1 else 16*30))
                    for v in targets:
                        o=ops[v-32]
                        ops[v-32]=ea.SSAOp(o.code,v,tuple(fresh if s==old.srcs[j] else s for s in o.srcs))
                # Move the final reduction packet with its product when it was originally adjacent.
                for z in (x,y):
                    for v in range(z+1,min(z+5,32+len(base))):
                        o=ops[v-32]
                        if o.code!='add' or sem[v][1]!=sem[z][1]:break
                        if p[v]==16*v:
                            p[v]=max(p[s] for s in o.srcs)+v-z
                ordered=order_ops(ops,p,pg.outputs)
                positions={o.dest:i for i,o in enumerate(ordered)}
                if all(positions[z]==z-32 for z in [x,y]):continue
                q=ea.canonicalize_ssa(ea.SSAProgram(ordered,pg.outputs))
                key=tuple((o.code,*sorted(o.srcs)) for o in q.ops),q.outputs
                if key in seen:continue
                seen.add(key)
                _,b,e,w,_,_=ea.extract_liveness_and_cliques(q)
                a=np.minimum(e,len(pref)-1)
                z=np.minimum(b,len(pref)-1)
                lb=(np.min(np.asarray(w)[:,None]*np.arange(1,9)*256+pref[a]-pref[z],axis=1).sum()
                       -np.arange(1,14,2)@pref[-1,:7])/256
                # Penalize broad reorderings that collapse the frozen price bound.
                distance=sum(abs(i-(o.dest-32)) for i,o in enumerate(ordered) if o.dest<32+len(base))
                shortlist.append((-(lb-665)+abs(lb-665)*0.1+distance*.16,ordinal,variant[0],q))
                ordinal+=1
    print('generated',len(seen),flush=True)
    for index,(_,_,mode,q) in enumerate(sorted(shortlist)[:int(sys.argv[4])],1):
        assn,cost,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=668,time_limit=.25)
        counts[(mode,cost)]+=1
        if assn:
            ir=ea.emit_ir_from_ssa(q,assn)
            assert ea.verify_and_score_ir(ir)==cost
            if cost<best:
                best=cost
                (W/f'local{seed}.ir').write_text(ir)
                print('BEST',mode,cost,exact,index,flush=True)
            if cost<=665:
                qsem=ea.decompile_semantics(q)
                key=tuple(qsem[o.dest] for o in q.ops if o.code!='copy')
                if key not in arithmetic:
                    arithmetic.add(key)
                    (W/f'localtie{seed}_{len(arithmetic)}.ir').write_text(ir)
            if cost<665:break
        if index%200==0:
            print('progress',index,'min',min(k[1] for k in counts),'ties',len(arithmetic),flush=True)
    print('FINAL',index,best,dict(counts),flush=True)
if __name__=='__main__':
    run(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
