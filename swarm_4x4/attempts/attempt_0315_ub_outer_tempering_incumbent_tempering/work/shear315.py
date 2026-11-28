import argparse
from sweep315 import *
from reduce315 import synthesize

def terms_for(outputs,ops):
    values={}
    for op in ops:
        if op.code=='mul':
            values[op.dest]=Counter({op.dest:1})
        else:
            a,b=map(values.__getitem__,op.srcs)
            value=a.copy()
            value.update({v:s*(1 if op.code=='add' else -1) for v,s in b.items()})
            values[op.dest]=value
    return [values[v] for v in outputs]

def transform(graph,tile,axis,r,t,sign,extra):
    core,sides,forms,_,_=graph
    roots=tile[3]
    reduction=terms_for(roots,core)
    a=list(UNIT)
    b=list(UNIT)
    if axis==0:
        for j in range(2):
            a[2*r+j]=combine(a[2*r+j],a[2*t+j],sign)
            reduction[2*r+j].update({v:-sign*c for v,c in reduction[2*t+j].items()})
    elif axis==1:
        for i in range(2):
            a[2*i+t]=combine(a[2*i+t],a[2*i+r],-sign)
        for j in range(2):
            b[2*r+j]=combine(b[2*r+j],b[2*t+j],sign)
    else:
        for i in range(2):
            b[2*i+t]=combine(b[2*i+t],b[2*i+r],-sign)
            reduction[2*i+t].update({v:sign*c for v,c in reduction[2*i+r].items()})
    reduction=[{v:c for v,c in terms.items() if c} for terms in reduction]
    if any(abs(c)>1 for terms in reduction for c in terms.values()):
        return
    products=[o for o in core if o.code=='mul']
    relevant={v for o in products for v in o.srcs}
    def act(side,vec):
        basis=(a,b)[side]
        return tuple(sum(vec[i]*basis[i][j] for i in range(4)) for j in range(4))
    projected={v:(side,act(side,vec)) for v,(side,vec) in forms.items() if v in relevant}
    if any(abs(c)>1 for _,vec in projected.values() for c in vec):
        return
    targets=[tuple(sorted({v for k,v in projected.values() if k==side})) for side in range(2)]
    options=[plans(t,extra) for t in targets]
    if not all(options):
        return
    spec=products,sides,projected,targets,[]
    # Ignore product identifiers and signs when identifying a tensor decomposition.
    # Fold the removed operand signs into the output coefficient vector.
    def key(m):
        vecs=sorted([projected[v] for v in m.srcs])
        sign=1
        normalized=[]
        for _,vec in vecs:
            s=next(c for c in vec if c)
            sign*=s
            normalized.append(tuple(s*c for c in vec))
        return tuple(normalized),tuple(sign*d.get(m.dest,0) for d in reduction)
    return spec,options,reduction,tuple(sorted(map(key,products)))

def strip(tile):
    old,_,_=prepare(tile,(0,0,0),'winograd')
    outputs=[base.outputs[4*r+c] for r,c in it.product(tile[0],tile[2])]
    definitions={o.dest:o for o in old}
    drop=set()
    ext=[]
    def visit(v):
        if v in tile[3]:
            return []
        op=definitions[v]
        if op.code=='mul':
            return [v]
        assert op.code=='add'
        drop.add(v)
        return [t for s in op.srcs for t in visit(s)]
    for o in outputs:
        ext.append(visit(o))
    return [o for o in old if o.dest not in drop],outputs,ext

def main(args):
    tile=tiles[args.tile]
    old,outputs,ext=strip(tile)
    controls=set()
    configs={}
    for flips in it.product((0,1),repeat=3):
        for kind in range(6):
            graph=signed_graph(tile,flips,kind)
            control=transform(graph,tile,0,0,1,0,0)
            assert control
            controls.add(control[-1])
    for flips in it.product((0,1),repeat=3):
        for kind in range(6):
            graph=signed_graph(tile,flips,kind)
            for axis,r,sign in it.product(range(3),range(2),(1,-1)):
                result=transform(graph,tile,axis,r,1-r,sign,args.extra)
                if result and result[-1] not in controls:
                    spec,options,reduction,key=result
                    size=sum(min(map(len,o)) for o in options)
                    rank=(size,sum(map(len,reduction)))
                    saved=configs.get(key)
                    if saved is None or rank<saved[0]:
                        configs[key]=(rank,axis,r,sign,flips,kind,spec,options,reduction)
    pool=sorted(configs.values(),key=lambda c:c[0])
    print('baseline orbit',len(controls),'distinct shears',len(pool),'ranks',Counter(c[0] for c in pool),flush=True)
    if not pool:
        return
    minsize=pool[0][0][0]
    pool=[c for c in pool if c[0][0]<=minsize+1]
    rng=random.Random(args.seed)
    best=1000
    n=0
    seen=set()
    begin=time.monotonic()
    while time.monotonic()-begin<args.seconds:
        rank,axis,r,sign,flips,kind,graph,options,reduction=pool[n%len(pool)] if n<len(pool) else rng.choice(pool)
        new=rebuild(graph,[rng.choice(o) for o in options])
        n+=1
        deadlines=[v+rng.uniform(-14,11) for v in tile[3]]
        points={}
        for i,coeffs in enumerate(reduction):
            for v in coeffs:
                points[v]=min(points.get(v,1000),deadlines[i])
        for op in reversed(new):
            for s in op.srcs:
                points[s]=min(points.get(s,1000),points[op.dest]-rng.uniform(.01,2.8))
        core=route(old,new,{o.dest:points[o.dest] for o in new},1,canonical=False)
        birth={o.dest:i+1 for i,o in enumerate(core)}
        positions={v:sum(o.dest<v for o in old)+sum(points[o.dest]<v for o in new) for v in outputs}
        merged=[terms|dict.fromkeys(es,1) for terms,es in zip(reduction,ext)]
        trial=synthesize((outputs,merged,core,birth,positions),rng,rng.choice((1,2,3,5)))
        if not trial:
            continue
        prog=canonicalize_ssa(SSAProgram(trial,base.outputs))
        key=tuple(prog.ops)
        if key in seen:
            continue
        seen.add(key)
        ir,cost,exact=measure(prog,cutoff=best-1,limit=.38)
        if ir:
            best=cost
            Path(args.output).write_text(ir)
            print('best',best,len(seen),exact,rank,axis,r,sign,flips,kind,flush=True)
    print('done',best,len(seen),'attempted',n,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=80)
    p.add_argument('--extra',type=int,default=0)
    p.add_argument('--seed',type=int,default=315)
    main(p.parse_args())
