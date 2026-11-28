import argparse
from functools import lru_cache
from collections import defaultdict
from probe315 import *
from cyclic import rotated

UNIT=tuple(tuple(int(i==j) for i in range(4)) for j in range(4))

def combine(a,b,sign):
    return tuple(x+sign*y for x,y in zip(a,b))

@lru_cache(None)
def plans(targets,extra):
    wanted=set(targets)-set(UNIT)
    found=set()
    def visit(known,ops,budget):
        missing=wanted-set(known)
        if not missing:
            # Canonicalize independent instruction order without losing edges.
            if all(any(t in (a,b) for _,a,b,_ in ops) for t,_,_,_ in ops if t not in wanted):
                found.add(tuple(sorted(ops)))
            return
        for i,a in enumerate(known):
            for j,b in enumerate(known):
                for s in (1,-1):
                    if s==1 and j<=i:
                        continue
                    t=combine(a,b,s)
                    if t in known or (t not in missing and not budget):
                        continue
                    if any(abs(v)>1 for v in t) or not any(t):
                        continue
                    visit(known+(t,),ops+((t,a,b,s),),budget-(t not in missing))
    visit(UNIT,(),extra)
    return tuple(sorted(found))

def signed_graph(tile,flips,kind):
    if kind<2:
        new=gadget(tile,flips,['winograd','winograd_alt'][kind])
    else:
        new=rotated(tile,flips,(kind-2)//2,bool(kind%2))
    muls=[o for o in new if o.code=='mul']
    boundary=new.index(muls[0])
    linear=new[:boundary]
    sides=[sorted({s for o in new for s in o.srcs if s<32 and (s>=16)==side}) for side in (False,True)]
    assert all(len(side)==4 for side in sides)
    forms={s:(side,v) for side,group in enumerate(sides) for s,v in zip(group,UNIT)}
    for o in linear:
        (side,a),(side2,b)=map(forms.__getitem__,o.srcs)
        assert side==side2
        forms[o.dest]=(side,combine(a,b,1 if o.code=='add' else -1))
    wants=[tuple(sorted({forms[s][1] for m in muls for s in m.srcs if forms[s][0]==side})) for side in range(2)]
    return new[boundary:],sides,forms,wants,linear

def rebuild(graph,options):
    core,sides,forms,wants,linear=graph
    fresh=1000
    mapping={}
    result=[]
    for side,(inputs,plan) in enumerate(zip(sides,options)):
        ids=dict(zip(UNIT,inputs))
        pending=list(plan)
        while pending:
            for op in pending:
                t,a,b,s=op
                if a in ids and b in ids:
                    pending.remove(op)
                    result.append(SSAOp('add' if s==1 else 'sub',fresh,(ids[a],ids[b])))
                    ids[t]=fresh
                    fresh+=1
                    break
            else:
                raise ValueError('cyclic linear plan')
        mapping.update({v:ids[t] for v,(k,t) in forms.items() if k==side and t in ids})
    for o in core:
        result.append(SSAOp(o.code,o.dest,tuple(mapping.get(s,s) for s in o.srcs)))
    return result

def variant(tile,new,rng,mode):
    weights=dict(zip(tile[3],tile[3]))
    roots=set(weights)
    offset=rng.uniform(-10,13) if mode else 0
    amplitude=rng.choice([2,4,7,13]) if mode else 0
    for op in reversed(new):
        if op.dest in roots:
            weights[op.dest]+=offset+rng.uniform(-amplitude,amplitude)
        else:
            weights[op.dest]+=rng.uniform(-amplitude,0.9*amplitude)
        for s in op.srcs:
            weights[s]=min(weights.get(s,1000),weights[op.dest]-.04)
    return {o.dest:weights[o.dest] for o in new}

def main(args):
    rng=random.Random(args.seed)
    seen=set()
    configs=[]
    tile=tiles[args.tile]
    old,_,_=prepare(tile,(0,0,0),'winograd')
    capture_order=defaultdict(list)
    owner=dict(enumerate(range(32)))
    for op in old:
        if op.code=='copy' and op.srcs[0] in owner:
            owner[op.dest]=owner[op.srcs[0]]
            capture_order[owner[op.dest]].append(op.dest)
    for flips in it.product((0,1),repeat=3):
        for kind in range(6):
            graph=signed_graph(tile,flips,kind)
            choices=[plans(wants,args.extra) for wants in graph[3]]
            assert all(choices)
            configs.append((flips,kind,graph,choices))
    print('configs',len(configs),'signed circuits',sum(len(left)*len(right) for _,_,_,(left,right) in configs),flush=True)
    start=time.monotonic()
    best=1000
    tried=0
    n=0
    while time.monotonic()-start < args.seconds:
        flips,kind,graph,choices=configs[n%len(configs)] if n<2*len(configs) else rng.choice(configs)
        mode=n//len(configs)
        n+=1
        new=rebuild(graph,[rng.choice(c) for c in choices])
        p=variant(tile,new,rng,mode)
        if mode and n%3:
            for o in new:
                nearby=[c for s in o.srcs for c in capture_order[s] if abs(c-p[o.dest])<=15]
                if nearby and rng.random()<.65:
                    p[o.dest]=min(nearby,key=lambda c:abs(c-p[o.dest]))+.01
        prog=route(old,new,p,1 if n%5 else -1)
        key=tuple(prog.ops)
        if key in seen:
            continue
        seen.add(key)
        tried+=1
        ir,cost,exact=measure(prog,cutoff=best-1,limit=.45)
        if ir and cost<best:
            best=cost
            Path(args.output).write_text(ir)
            print('best',best,'trial',tried,'config',flips,kind,'exact',exact,flush=True)
    print('done',best,tried,'distinct programs',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=70)
    p.add_argument('--seed',type=int,default=315)
    p.add_argument('--extra',type=int,default=0)
    main(p.parse_args())
