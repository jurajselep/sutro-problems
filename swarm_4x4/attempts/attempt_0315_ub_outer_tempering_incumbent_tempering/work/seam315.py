import argparse
from collections import defaultdict
from probe315 import *

def profile(prog,tile):
    rows,inner,cols,_=tile
    tile_inputs={4*i+k for i,k in it.product(rows,inner)}|{16+4*k+j for k,j in it.product(inner,cols)}
    owners=dict(enumerate(range(32)))
    supports={v:{v} for v in owners}
    hot=set()
    exterior_products=set()
    for op in prog.ops:
        if op.code=='copy' and op.srcs[0] in owners:
            owners[op.dest]=owners[op.srcs[0]]
        pure=all(s in supports for s in op.srcs)
        if pure:
            union=set.union(*(supports[s] for s in op.srcs))
        if pure and op.code!='mul':
            supports[op.dest]=union
        if op.code=='mul' and not union<=tile_inputs:
            exterior_products.add(op.dest)
        if (pure and union<=tile_inputs) or any(s in hot for s in op.srcs):
            hot.add(op.dest)
    return owners,hot,exterior_products

def proposal(prog,meta,rng,kind):
    ops=list(prog.ops)
    owner,hot,exterior=meta
    movable=[i for i,o in enumerate(ops) if o.dest not in exterior]
    focus=[i for i in movable if ops[i].dest in hot]
    if kind==0:
        # Move a pair of linked instructions independently into a common cut.
        pos={o.dest:i for i,o in enumerate(ops)}
        i=rng.choice(focus)
        op=ops[i]
        adjacent=[pos[s] for s in op.srcs if s in hot and s not in exterior]
        adjacent.extend(j for j in focus if op.dest in ops[j].srcs)
        subset={i}
        if adjacent:
            subset.add(rng.choice(adjacent))
        if rng.random()<.25:
            subset.update(j for j in focus if any(ops[k].dest in ops[j].srcs for k in subset))
        block=[ops[j] for j in sorted(subset)]
        core=[o for j,o in enumerate(ops) if j not in subset]
        at=rng.randint(max(0,i-21),min(len(core),i+21))
        pending={o.dest:o for o in block}
        place={o.dest:at+rng.choice([-2,-1,0,0,0,1,2]) for o in block}
        out=[]
        def emit(v):
            if v in pending:
                o=pending.pop(v)
                for s in o.srcs:
                    emit(s)
                out.append(o)
        core_pos={o.dest:j for j,o in enumerate(core)}
        for o in block:
            place[o.dest]=max(place[o.dest],max((core_pos.get(s,-1)+1 for s in o.srcs),default=0))
            for s in o.srcs:
                if s in pending:
                    place[o.dest]=max(place[o.dest],place[s])
        for j,o in enumerate(core):
            for x in block:
                if j>=place[x.dest]:
                    emit(x.dest)
            for s in o.srcs:
                emit(s)
            out.append(o)
        for o in block:
            emit(o.dest)
        ops=out
    elif kind==1:
        # Reschedule individual linear instructions within their complete legal gap.
        i=rng.choice(focus if rng.random()<.8 else movable)
        op=ops.pop(i)
        low=max((j+1 for j,o in enumerate(ops) if o.dest in op.srcs),default=0)
        high=next((j for j,o in enumerate(ops) if op.dest in o.srcs),len(ops))
        candidates=[low,high,rng.randint(low,high),max(low,min(high,i+rng.randint(-9,9)))]
        ops.insert(rng.choice(candidates),op)
    else:
        # Move a contiguous run of uses of one input to a single available replica.
        bindings=defaultdict(list)
        positions={v:-1 for v in range(32)}
        for i,o in enumerate(ops):
            positions[o.dest]=i
            for j,s in enumerate(o.srcs):
                if s in owner and (o.code!='copy' or kind==3):
                    bindings[owner[s]].append((i,j,s))
        viable=[v for v in bindings if sum(a==v for a in owner.values())>1]
        value=rng.choice(viable)
        accesses=bindings[value]
        l=rng.randrange(len(accesses))
        r=rng.randrange(l+1,len(accesses)+1)
        options=[a for a,v in owner.items() if v==value and positions[a]<accesses[l][0]]
        target=rng.choice(options)
        for i,j,s in accesses[l:r]:
            op=ops[i]
            args=list(op.srcs)
            args[j]=target
            ops[i]=SSAOp(op.code,op.dest,tuple(args))
    return canonicalize_ssa(SSAProgram(ops,prog.outputs))

def main(args):
    ir=Path(args.source).read_text()
    initial,_=parse_ir_to_ssa(ir)
    best=verify_and_score_ir(ir)
    Path(args.output).write_text(ir)
    tile=tiles[args.tile]
    rng=random.Random(args.seed)
    beam=[(best,initial)]
    seen={tuple(initial.ops)}
    memo={}
    checked=Counter()
    improved=Counter()
    start=time.monotonic()
    while time.monotonic()-start<args.seconds:
        current,prog=rng.choice(beam)
        key=tuple(prog.ops)
        if key not in memo:
            memo[key]=profile(prog,tile)
        kind=rng.choice((0,0,1,1,1,2,3))
        next_prog=proposal(prog,memo[key],rng,kind)
        key=tuple(next_prog.ops)
        if key in seen:
            continue
        seen.add(key)
        checked[kind]+=1
        ir,cost,exact=measure(next_prog,cutoff=min(current+3,best+4),limit=.22)
        if not ir or cost>best+2:
            continue
        if cost<best:
            improved[kind]+=1
            best=cost
            Path(args.output).write_text(ir)
            print('best',best,'move',kind,'exact',exact,dict(checked),flush=True)
        beam=[entry for entry in beam if entry[0]<=best+2]
        beam.append((cost,next_prog))
        if len(beam)>14:
            scores=[score for score,_ in beam]
            worst=max(scores)
            del beam[rng.choice([i for i,score in enumerate(scores) if score==worst])]
    print('done',best,dict(checked),dict(improved),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=90)
    p.add_argument('--seed',type=int,default=315)
    main(p.parse_args())
