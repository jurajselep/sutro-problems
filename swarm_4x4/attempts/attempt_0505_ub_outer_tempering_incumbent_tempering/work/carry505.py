"""Use an already materialized tile output as a signed decoder anchor."""
import functools
from packets505 import *

def addvec(a,b,sign=1):
    c=Counter(dict(a))
    c.update({k:sign*v for k,v in b})
    return tuple(sorted((k,v) for k,v in c.items() if v))

def algebra(prog):
    vectors={i:((i,1),) for i in range(32)}
    for o in prog.ops:
        if o.code=='mul':
            vectors[o.dest]=((o.dest,1),)
        elif o.code=='copy':
            vectors[o.dest]=vectors[o.srcs[0]]
        else:
            a,b=(vectors[s] for s in o.srcs)
            vectors[o.dest]=addvec(a,b,1 if o.code=='add' else -1)
    return vectors

def covers(residual,candidates):
    # Each correction supplies a disjoint subset of the signed residual.
    # Retain all minimum covers, and the shortest near-minimum covers.
    @functools.lru_cache(None)
    def pick(todo):
        if not todo:
            return ((),)
        first=min(todo)
        out=set()
        for v,sign,support in candidates:
            if first in support and support<=todo:
                for tail in pick(todo-support):
                    out.add(tuple(sorted(((v,sign),*tail))))
        return tuple(sorted(out,key=lambda x:(len(x),x))[:22])
    return pick(frozenset(residual))

def variants(prog,tile,rng,mode):
    vectors=algebra(prog)
    roots=[prog.outputs[4*i+j] for i,j in it.product(tile[0],tile[2])]
    locked={s for o in prog.ops for s in o.srcs}
    roots=[v for v in roots if v not in locked]
    region=tile_region(prog,tile)
    definite={o.dest:i for i,o in enumerate(prog.ops)}
    anchors=[v for v in prog.outputs if v in region] if mode=='exit' else sorted(region-set(prog.outputs))
    tests=[]
    for target in roots:
        for anchor in anchors:
            if anchor==target or not vectors[anchor] or min(dict(vectors[anchor]))<32:
                continue
            if len(vectors[anchor])<2:
                continue
            for sign in (1,-1):
                residual=addvec(vectors[target],vectors[anchor],-sign)
                if not residual or len(residual)>12 or any(abs(k)>1 for _,k in residual):
                    continue
                eligible=[]
                signed=frozenset(residual)
                for v,vec in vectors.items():
                    if v in (target,anchor) or not vec or len(vec)>len(residual):
                        continue
                    for s in (1,-1):
                        support=frozenset((k,s*c) for k,c in vec)
                        if support <= signed:
                            eligible.append((v,s,support))
                for path in covers(signed,eligible):
                    if len(path)<=6:
                        tests.append((target,anchor,sign,path))
    rng.shuffle(tests)
    for target,anchor,sign,path in tests:
        for sweep in range(3):
            order=list(path)
            if not sweep:
                order.sort(key=lambda x:definite[x[0]])
            elif sweep==1:
                order.sort(key=lambda x:-definite[x[0]])
            else:
                rng.shuffle(order)
            order.insert(0,(anchor,sign))
            if not any(s>0 for _,s in order):
                continue
            ins=next(i for i,(_,s) in enumerate(order) if s==1)
            carry,_=order.pop(ins)
            replacement=collections.defaultdict(list)
            slot=definite[carry]
            for i,(v,s) in enumerate(order,1):
                slot=max(slot,definite[v])
                if sweep==2:
                    slot=max(slot,definite[target])
                d=target if i==len(order) else 1000+i
                replacement[slot].append(SSAOp('add' if s==1 else 'sub',d,(carry,v)))
                carry=d
            new=[]
            for i,o in enumerate(prog.ops):
                if o.dest!=target:
                    new.append(o)
                new.extend(replacement[i])
            yield canonicalize_ssa(SSAProgram(new,prog.outputs)),(target,anchor,sign,path)

def main(args):
    start=time.monotonic()
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    best=verify_and_score_ir(raw)
    seen=set()
    measured=0
    low=2000
    winner=None
    for p,plan in variants(prog,tiles[args.tile],rng,args.mode):
        if time.monotonic()-start>args.seconds:
            break
        if tuple(p.ops) in seen:
            continue
        seen.add(tuple(p.ops))
        ass,cost,exact=solve_tier_exact(p,time_limit=.25)
        if not exact or ass is None:
            continue
        measured+=1
        if cost<low:
            ir=emit_ir_from_ssa(p,ass)
            assert verify_and_score_ir(ir)==cost
            low=cost
            winner=ir
            print('best variant',cost,'delta',cost-best,'plan',plan,breakdown(ir),flush=True)
        if cost<best:
            Path(args.out).write_text(winner)
    if winner:
        Path(args.out).write_text(winner)
    print('done',len(seen),measured,low,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--mode',choices=('exit','prefix'),default='exit')
    p.add_argument('--seconds',type=float,default=80)
    p.add_argument('--seed',type=int,default=505)
    main(p.parse_args())
