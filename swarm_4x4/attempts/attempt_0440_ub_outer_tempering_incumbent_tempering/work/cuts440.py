"""Live-endpoint descent coupled to migration of a tile input consumer group."""
import argparse
from splice440 import *

def analyze(p, idx):
    rows,inner,cols,_=tiles[idx]
    a={4*i+k for i,k in it.product(rows,inner)}
    b={16+4*k+j for k,j in it.product(inner,cols)}
    supported={v:{v} for v in range(32)}
    owner={v:v for v in range(32)}
    hot=set()
    users=defaultdict(list)
    for o in p.ops:
        if o.code=='copy' and o.srcs[0] in owner:
            owner[o.dest]=owner[o.srcs[0]]
        if all(s in supported for s in o.srcs):
            ss=[supported[v] for v in o.srcs]
            if o.code=='mul':
                if (ss[0]<=a and ss[1]<=b) or (ss[1]<=a and ss[0]<=b):
                    hot.add(o.dest)
            else:
                supported[o.dest]=set.union(*ss)
                if len(supported[o.dest])>1 and supported[o.dest]<=a|b:
                    hot.add(o.dest)
        elif any(s in hot for s in o.srcs):
            hot.add(o.dest)
        for s in o.srcs:
            users[s].append(o.dest)
    return sorted(hot),users,owner,a|b

def intervals(p,idx):
    hot,users,owner,chosen=analyze(p,idx)
    before={o.dest:o for o in p.ops}
    relevant=set(hot)
    for v in hot:
        relevant|={s for s in before[v].srcs if s in before}
    for v in owner:
        if owner[v] in chosen and v>=32:
            relevant.add(v)
    return sorted(relevant),users,owner

def retime(p,idx,rng):
    relevant,users,owner=intervals(p,idx)
    rng.shuffle(relevant)
    for v in relevant:
        o=p.ops[v-32]
        remaining=p.ops[:v-32]+p.ops[v-31:]
        pos={z.dest:i for i,z in enumerate(remaining)}
        lo=max(pos.get(s,-1)+1 for s in o.srcs)
        hi=min((pos[u] for u in users[v]),default=len(remaining))
        points={lo,hi,max(lo,min(hi,v-32-1)),max(lo,min(hi,v-32+1))}
        for s in o.srcs:
            for u in users[s]:
                if u in pos:
                    points.add(pos[u])
                    points.add(pos[u]+1)
        # Moving a reader across a sibling reader changes which read kills
        # the source; the other points are the first and last legal cut.
        for at in sorted(points):
            if lo<=at<=hi and at!=v-32:
                yield canonicalize_ssa(SSAProgram(remaining[:at]+[o]+remaining[at:],p.outputs))

def restage(p,idx,rng):
    relevant,users,owner=intervals(p,idx)
    ops=p.ops
    groups=defaultdict(list)
    for v,r in owner.items():
        groups[r].append(v)
    copy_list=[v for v in relevant if v>=32 and v in owner]
    rng.shuffle(copy_list)
    for copy in copy_list:
        origin=owner[copy]
        prev=ops[copy-32].srcs[0]
        live=sorted(u for v in groups[origin] for u in users[v]
                    if ops[u-32].code!='copy')
        variants=[]
        # Move the copy and redefine its consumer suffix together.
        for other in groups[origin]:
            if other>=copy:
                continue
            variants.append((None,tuple(u for u in live if u>copy and copy in ops[u-32].srcs),other))
            suffix=[u for u in live if u>other]
            for i in range(len(suffix)):
                for at in (suffix[i],max(other+1,suffix[i]-1)):
                    variants.append((at,tuple(suffix[i:]),other))
        for position,group,source in variants:
            if not group:
                continue
            targets=set(group)
            result=[]
            routed=source if position is None else 1000
            for o in ops:
                if o.dest==position:
                    result.append(SSAOp('copy',1000,(source,)))
                if o.dest in targets:
                    o=SSAOp(o.code,o.dest,tuple(routed if owner.get(v)==origin else v for v in o.srcs))
                result.append(o)
            yield canonicalize_ssa(SSAProgram(result,p.outputs))

def main(args):
    raw=Path(args.input).read_text()
    best=verify_and_score_ir(raw)
    p,_=parse_ir_to_ssa(raw)
    beam=[(best,p)]
    rng=random.Random(args.seed)
    seen={tuple(p.ops)}
    start=time.monotonic()
    attempts=Counter()
    while beam and time.monotonic()-start < args.seconds:
        score,p=beam.pop(0)
        pair=[iter(retime(p,args.tile,rng)),iter(restage(p,args.tile,rng))]
        active=[0,1]
        while active and time.monotonic()-start<args.seconds:
            k=rng.choice(active)
            q=next(pair[k],None)
            if q is None:
                active.remove(k)
                continue
            if tuple(q.ops) in seen:
                continue
            seen.add(tuple(q.ops))
            attempts[k]+=1
            ir,cost,exact=measure(q,cutoff=min(best+2,score+2),limit=.3)
            if ir:
                if cost<best:
                    best=cost
                    Path(args.output).write_text(ir)
                    print('best',best,'move',k,'exact',exact,'traces',dict(attempts),flush=True)
                beam.append((cost,q))
                rng.shuffle(beam)
                beam.sort(key=lambda x:x[0])
                beam=beam[:20]
    print('done',best,'traces',dict(attempts),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('input')
    p.add_argument('output')
    p.add_argument('--seconds',type=float,default=85)
    p.add_argument('--seed',type=int,default=440)
    main(p.parse_args())
