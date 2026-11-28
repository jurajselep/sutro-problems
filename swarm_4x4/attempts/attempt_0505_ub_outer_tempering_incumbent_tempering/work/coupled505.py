"""Joint two-output decoder cuts with shared signed correction nodes."""
from carry505 import *

def paths(prog,tile):
    vectors=algebra(prog)
    roots={prog.outputs[4*i+j] for i,j in it.product(tile[0],tile[2])}
    readers={s for o in prog.ops for s in o.srcs}
    targets=roots-readers
    region=tile_region(prog,tile)
    for anchor in sorted(region-roots):
        anchor_vec=vectors[anchor]
        if len(anchor_vec)<2 or min(dict(anchor_vec))<32:
            continue
        for target in sorted(targets):
            residual=addvec(vectors[target],anchor_vec,-1)
            if not residual or any(abs(c)>1 for _,c in residual):
                continue
            signed=frozenset(residual)
            choices=[]
            for v,vec in vectors.items():
                if not vec or v in roots:
                    continue
                for s in (1,-1):
                    vecset=frozenset((k,c*s) for k,c in vec)
                    if vecset<=signed:
                        choices.append((v,s,vecset))
            for residual_path in covers(residual,choices):
                if len(residual_path)<=5:
                    yield target,anchor,residual_path

def build(prog,plans,rng):
    old={o.dest:i for i,o in enumerate(prog.ops)}
    roots={target for target,_,_ in plans}
    insertion=collections.defaultdict(list)
    created={}
    ready=dict(old)
    fresh=1000

    def join(x,s,y,t,target=None):
        nonlocal fresh
        if s==t:
            code='add'
            pair=tuple(sorted((x,y)))
            sign=s
        else:
            code='sub'
            pair=(x,y) if s==1 else (y,x)
            sign=1
        if target is None and (code,pair) in created:
            return created[code,pair],sign
        if target is None:
            target=fresh
            fresh+=1
            created[code,pair]=target
        slot=max(ready[x],ready[y])
        if target in roots and rng.random()<.65:
            slot=max(slot,old[target])
        ready[target]=slot
        insertion[slot].append(SSAOp(code,target,pair))
        return target,sign

    first_terms={}
    if len(plans)==2 and plans[0][1]==plans[1][1]:
        common=sorted(set(plans[0][2])&set(plans[1][2]))
        if common:
            x,s=rng.choice(common)
            for target,_,_ in plans:
                first_terms[target]=(x,s)
    for target,anchor,terms in plans:
        rest=list(terms)
        carry=(anchor,1)
        if target in first_terms and len(rest)>1:
            term=first_terms[target]
            carry=join(*carry,*term)
            rest.remove(term)
        queue=[carry]+rest
        while len(queue)>1:
            if len(queue)==2:
                a,b=0,1
            elif rng.random()<.55:
                a,b=sorted(rng.sample(range(len(queue)),2))
            else:
                a,b=sorted(sorted(range(len(queue)), key=lambda i:ready[queue[i][0]])[:2])
            y,t=queue.pop(b)
            x,s=queue.pop(a)
            result,sign=join(x,s,y,t,target if not queue else None)
            if result==target and sign!=1:
                return None
            queue.insert(0,(result,sign))
    out=[]
    for i,o in enumerate(prog.ops):
        if o.dest not in roots:
            out.append(o)
        out.extend(insertion[i])
    return canonicalize_ssa(SSAProgram(out,prog.outputs))

def search(args):
    start=time.monotonic()
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    best=verify_and_score_ir(raw)
    Path(args.out).write_text(raw)
    seen=set()
    trials=solved=0
    while time.monotonic()-start<args.seconds:
        choices=list(paths(prog,tiles[args.tile]))
        pairs=[(a,b) for a,b in it.combinations(choices,2) if a[0]!=b[0] and
               (a[1]==b[1] or rng.random()<.06)]
        if not choices:
            break
        improved=False
        for trial in range(3200):
            if time.monotonic()-start>=args.seconds:
                break
            plan=rng.choice(pairs) if pairs and rng.random()<.78 else (rng.choice(choices),)
            p=build(prog,plan,rng)
            trials+=1
            if p is None or tuple(p.ops) in seen:
                continue
            seen.add(tuple(p.ops))
            ass,cost,exact=solve_tier_exact(p,cutoff=best,time_limit=.12)
            if not exact or ass is None:
                continue
            solved+=1
            if cost<best:
                raw=emit_ir_from_ssa(p,ass)
                assert verify_and_score_ir(raw)==cost
                best,prog=cost,p
                Path(args.out).write_text(raw)
                print('best',best,trials,len(seen),plan,breakdown(raw),flush=True)
                improved=True
                break
        if not improved:
            break
    print('done',trials,len(seen),solved,best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--seconds',type=float,default=85)
    p.add_argument('--seed',type=int,default=505)
    search(p.parse_args())
