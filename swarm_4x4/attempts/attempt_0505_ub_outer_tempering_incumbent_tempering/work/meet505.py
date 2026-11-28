"""Meet in the middle on signed correction vectors, including cancellation."""
from carry505 import *

def signed(a,s):
    return tuple((k,c*s) for k,c in a)

def emit(prog,target,path,style,rng):
    pos={o.dest:i for i,o in enumerate(prog.ops)}
    head=path[0]
    rest=list(path[1:])
    if style==0:
        rest.sort(key=lambda x:pos[x[0]])
    elif style==1:
        rest.sort(key=lambda x:-pos[x[0]])
    else:
        rng.shuffle(rest)
    order=[head]+rest
    pos_head=next((i for i,(_,s) in enumerate(order) if s==1),None)
    if pos_head is None:
        return None
    carry,_=order.pop(pos_head)
    placement=collections.defaultdict(list)
    slot=pos[carry]
    for i,(v,s) in enumerate(order,1):
        slot=max(slot,pos[v])
        if style==2:
            slot=max(pos[target],slot)
        d=target if i==len(order) else 1000+i
        placement[slot].append(SSAOp('add' if s>0 else 'sub',d,(carry,v)))
        carry=d
    return canonicalize_ssa(SSAProgram([u for i,o in enumerate(prog.ops)
        for u in (([] if o.dest==target else [o])+placement[i])],prog.outputs))

def search(args):
    start=time.monotonic()
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,phys=parse_ir_to_ssa(raw)
    vectors=algebra(prog)
    tile=tiles[args.tile]
    region=tile_region(prog,tile)
    locked={s for o in prog.ops for s in o.srcs}
    roots=[prog.outputs[4*i+j] for i,j in it.product(tile[0],tile[2])]
    quadratic=[o.dest for o in prog.ops if vectors[o.dest] and min(dict(vectors[o.dest]))>=32]
    op_cost=lambda v: addr_cost(phys[v])
    groups=collections.defaultdict(set)
    for target in roots:
        if target in locked:
            continue
        best_anchors=roots if args.mode=='exit' else sorted(region.intersection(quadratic)-set(roots))
        for anchor in best_anchors:
            if anchor==target or len(vectors[anchor])<2:
                continue
            available_support=set(dict(vectors[target]))|set(dict(vectors[anchor]))
            options=[(v,s,signed(vectors[v],s)) for v in quadratic if v not in (target,anchor)
                     and set(dict(vectors[v])).intersection(available_support) for s in (1,-1)]
            first=collections.defaultdict(list)
            first[()].append(())
            for j,(v,s,x) in enumerate(options):
                first[x].append(((v,s),))
                for w,t,y in options[j+1:]:
                    if v!=w:
                        first[addvec(x,y)].append(tuple(sorted(((v,s),(w,t)))))
            for sign in (1,-1):
                residual=addvec(vectors[target],vectors[anchor],-sign)
                for x,links in first.items():
                    y=addvec(residual,x,-1)
                    for left,right in it.product(links,first.get(y,())):
                        path=tuple(sorted(left+right))
                        if not path or len({v for v,s in path})!=len(path):
                            continue
                        groups[target,anchor,sign].add(path)
    paths=[]
    for (target,anchor,sign),pool in groups.items():
        options=sorted(pool,key=lambda x:(len(x),sum(op_cost(v) for v,s in x),x))
        paths.extend((target,((anchor,sign),)+path) for path in options[:40])
    rng.shuffle(paths)
    base=verify_and_score_ir(raw)
    best=10000
    seen=set()
    scored=0
    for target,path in paths:
        if time.monotonic()-start>args.seconds:
            break
        for style in range(3):
            p=emit(prog,target,path,style,rng)
            if p is None or tuple(p.ops) in seen:
                continue
            seen.add(tuple(p.ops))
            ass,cost,exact=solve_tier_exact(p,cutoff=None if best==10000 else best,time_limit=.1)
            if not exact or ass is None:
                continue
            ir=emit_ir_from_ssa(p,ass)
            assert verify_and_score_ir(ir)==cost
            scored+=1
            if cost<best:
                best=cost
                Path(args.out).write_text(ir)
                print(len(seen),cost,cost-base,target,path,breakdown(ir),flush=True)
    print('done',len(groups),len(paths),len(seen),scored,best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--mode',choices=('exit','prefix'),default='exit')
    p.add_argument('--seconds',type=float,default=85)
    p.add_argument('--seed',type=int,default=505)
    search(p.parse_args())
