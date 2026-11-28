import argparse
from collections import defaultdict
from probe315 import *

def model(prog,tile):
    roots=[prog.outputs[4*r+c] for r,c in it.product(tile[0],tile[2])]
    definitions={o.dest:o for o in prog.ops}
    drop=set()
    def linear(v):
        op=definitions[v]
        if op.code=='mul':
            return Counter({v:1})
        drop.add(v)
        a,*rest=op.srcs
        result=linear(a)
        if rest:
            result.update({t:coef if op.code=='add' else -coef for t,coef in linear(rest[0]).items()})
        return result
    targets=[{v:s for v,s in linear(root).items() if s} for root in roots]
    assert all(abs(s)==1 for t in targets for s in t.values())
    core=[op for op in prog.ops if op.dest not in drop]
    assert not any(set(o.srcs)&drop for o in core)
    birth={o.dest:i+1 for i,o in enumerate(core)}
    original_positions={}
    i=0
    for o in prog.ops:
        if o.dest in roots:
            original_positions[o.dest]=i
        if o.dest not in drop:
            i+=1
    return roots,targets,core,birth,original_positions

def synthesize(model,rng,mode):
    roots,targets,core,birth,original_positions=model
    todo=[t.copy() for t in targets]
    fresh=max(*birth,*roots)+1
    first_fresh=fresh
    produced=[]
    availability=birth.copy()
    while True:
        options=defaultdict(list)
        for i,t in enumerate(todo):
            for a,b in it.combinations(sorted(t),2):
                options[a,b,t[a]*t[b]].append(i)
        if not options:
            break
        choices=[]
        for (a,b,p),users in options.items():
            for first,second in [(a,b),(b,a)] if p==-1 else [(a,b)]:
                if any(len(todo[i])==2 and todo[i][first]==-1 for i in users):
                    # A negative terminal cannot be emitted by this orientation.
                    continue
                at=max(availability[a],availability[b])
                width=at-min(availability[a],availability[b])
                multi=len(users)-1
                score=(1+mode)*multi-.023*at-.05*width+rng.uniform(0,1.7)
                choices.append((score,first,second,p,users))
        if not choices:
            return
        _,a,b,p,users=max(choices)
        n=fresh
        fresh+=1
        availability[n]=max(availability[a],availability[b])
        produced.append((n,a,b,p))
        for i in users:
            t=todo[i]
            t[n]=t.pop(a)
            del t[b]
    if not all(len(t)==1 and next(iter(t.values()))==1 for t in todo):
        return
    rename={next(iter(t)):r for t,r in zip(todo,roots)}
    if len(rename)!=4 or any(n<first_fresh for n in rename):
        return
    # Interleave the new shared reductions with the remaining exterior products.
    deadline={n:original_positions[r]+rng.randint(-5,8) for n,r in rename.items()}
    for n,a,b,_ in reversed(produced):
        end=deadline.get(n,len(core))
        for s in (a,b):
            deadline[s]=min(deadline.get(s,len(core)),end)
    slots=defaultdict(list)
    gaps=birth.copy()
    delay=rng.choice((0,0,.15,.3,.75,1))
    for n,a,b,p in produced:
        low=max(gaps[a],gaps[b])
        latest=max(low,min(len(core),deadline[n]))
        gap=round(low+delay*(latest-low))
        gaps[n]=gap
        dst,l,r=(rename.get(v,v) for v in (n,a,b))
        slots[gap].append(SSAOp('add' if p==1 else 'sub',dst,(l,r)))
    return [o for i in range(len(core)+1) for o in slots[i]+core[i:i+1]]

def main(args):
    source=Path(args.source).read_text()
    prog,_=parse_ir_to_ssa(source)
    layout=model(prog,tiles[args.tile])
    best=verify_and_score_ir(source)
    Path(args.output).write_text(source)
    rng=random.Random(args.seed)
    seen=set()
    dropped=0
    begin=time.monotonic()
    while time.monotonic()-begin<args.seconds:
        ops=synthesize(layout,rng,rng.choice((.2,1,2,4)))
        if not ops:
            dropped+=1
            continue
        trial=canonicalize_ssa(SSAProgram(ops,prog.outputs))
        key=tuple(trial.ops)
        if key in seen:
            continue
        seen.add(key)
        ir,cost,exact=measure(trial,cutoff=best-1,limit=.27)
        if ir:
            best=cost
            print('best',best,len(seen),exact,'reduction_ops',len(ops)-len(layout[2]),flush=True)
            Path(args.output).write_text(ir)
    print('done',best,len(seen),'signed failures',dropped,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=80)
    p.add_argument('--seed',type=int,default=315)
    main(p.parse_args())
