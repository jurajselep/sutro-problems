"""Explore both sides of one released slot, from a scored merge."""
import argparse
import ast
from heapq import heappop,heappush
from probe import *

def main(a):
    details=ast.literal_eval((WORK/f'{a.start}.recipe').read_text())
    seed=Path(details['seed'])
    p, old=ea.parse_ir_to_ssa(seed.read_text())
    model=Rents(p)
    b0,e0=lives(p.ops,p.outputs)
    pair=details['pair']
    x,y=pair
    cheap=details['cheap']
    span=max(e0[v]-b0[v] for v in pair)
    comp,addr=details['hits'][0]
    tier=ea.addr_cost(addr)
    assert addr==old[cheap]
    nodes={v:ea.SSAOp(k,v,s) for v,k,s in details['schedule']}
    marks={v for v in nodes if v!=x and b0[cheap]<b0[v]<=e0[cheap]}
    first=tuple(nodes)
    rng=random.Random(542)
    queue=[]
    n=0
    count=Counter()
    seen=set()
    best=(a.cap+1,0)
    deadline=time.monotonic()+a.seconds
    def trial(order):
        nonlocal n,best
        if order in seen:
            return
        seen.add(order)
        raw=[nodes[v] for v in order]
        b,e=lives(raw,p.outputs)
        if any(b[s]>=b[o.dest] for o in raw for s in o.srcs):
            count['dependency']+=1
            return
        shrink=span-(e[x]-b[x])
        if shrink < -1:
            count['too long']+=1
            return
        if not (any(b[comp]<b[v]<=e[comp] for v in marks) or max(b[comp],b0[cheap])<min(e[comp],e0[cheap])):
            count['handoff']+=1
            return
        q=valid(raw,p.outputs)
        target=order.index(comp)+32
        dual=model.lower(q,raw,(target,),tier)
        if dual>max(667,a.cap+1)*SCALE:
            count['dual queue cutoff']+=1
            return
        n+=1
        heappush(queue,(dual/SCALE+.10*max(0,1-shrink)+rng.random()*.095,n,order))
        if shrink<=0 or dual>min(a.cap,best[0])*SCALE:
            count['outside candidate cutoff']+=1
            return
        loc,score,exact=allocate(q,cutoff=min(a.cap,best[0])+1,eligible=(target,),eligible_tier=tier,max_tier=8,time_limit=.65)
        if loc is None:
            count['priced cutoff' if score<10**9 else 'undecided']+=1
            return
        count[(score,exact)]+=1
        if (score,-shrink)>=best:
            return
        best=(score,-shrink)
        active=loc[target]
        if active!=addr:
            loc={v:addr if z==active else active if z==addr else z for v,z in loc.items()}
        ir=ea.emit_ir_from_ssa(q,loc)
        assert ea.verify_and_score_ir(ir)==score
        data={**details,'shrink':shrink,'score':score,'exact':exact,'schedule':[(o.dest,o.code,o.srcs) for o in raw]}
        (WORK/f'{a.label}.ir').write_text(ir)
        (WORK/f'{a.label}.recipe').write_text(repr(data)+'\n')
        print('witness',score,shrink,'iterations',count,flush=True)
    trial(first)
    allowed=set()
    for v in {x,comp,*marks,*details['picks']}:
        at=first.index(v)
        allowed.update(first[max(0,at-4):at+5])
    while queue and time.monotonic()<deadline:
        _,_,order=heappop(queue)
        count['expanded']+=1
        for i,v in enumerate(order):
            if v not in allowed:
                continue
            for w in (1,2,3,4):
                if i+w>len(order):
                    continue
                remaining=order[:i]+order[i+w:]
                for j in range(max(0,i-6),min(len(remaining),i+6)+1):
                    if j!=i:
                        trial(remaining[:j]+order[i:i+w]+remaining[j:])
    print('finish',len(seen),dict(count),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('label')
    p.add_argument('--seconds',type=int,default=135)
    p.add_argument('--cap',type=int,default=667)
    main(p.parse_args())
