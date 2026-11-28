"""Retiming by extracting a producer/consumer packet from the fused schedule."""
from collections import defaultdict
import argparse
from fused377 import *

def model(prog, tile):
    support = {i:frozenset((i,)) for i in range(32)}
    consumers = defaultdict(set)
    bydest = {}
    rows,inner,cols,_ = tile
    left = {4*i+k for i,k in it.product(rows,inner)}
    right = {16+4*k+j for k,j in it.product(inner,cols)}
    tile_dep = set()
    inputs = {i:i for i in range(32)}
    for o in prog.ops:
        bydest[o.dest] = o
        for x in o.srcs:
            consumers[x].add(o.dest)
        if o.code=='copy' and o.srcs[0] in inputs:
            inputs[o.dest] = inputs[o.srcs[0]]
        if o.code in ('add','sub','copy') and all(s in support for s in o.srcs):
            support[o.dest] = frozenset.union(*(support[s] for s in o.srcs))
        if o.code=='mul':
            a,b = o.srcs
            assert a in support and b in support
            if (support[a]<=left and support[b]<=right) or (support[b]<=left and support[a]<=right):
                tile_dep.add(o.dest)
        if any(x in tile_dep for x in o.srcs):
            tile_dep.add(o.dest)
    return bydest,consumers,tile_dep,inputs

def packet_move(prog, model_state, rng):
    bydest,consumers,hot,inputs = model_state
    root = rng.choice(sorted(hot))
    ids = {root}
    direction = rng.choice((-1,1))
    frontier = [root]
    # Include a small branch of the output DAG, including its exterior
    # contribution when it is a one-consumer product or accumulator.
    count = rng.choice((1,2,2,3,4))
    while frontier and len(ids)<count:
        v = frontier.pop()
        neigh = bydest[v].srcs if direction==-1 else sorted(consumers[v])
        neigh = [x for x in neigh if x in bydest and x not in ids]
        rng.shuffle(neigh)
        for x in neigh[:count-len(ids)]:
            ids.add(x)
            frontier.append(x)
    packet = [o for o in prog.ops if o.dest in ids]
    rest = [o for o in prog.ops if o.dest not in ids]
    positions = {o.dest:i for i,o in enumerate(rest)}
    lower = max((positions.get(s,-1)+1 for o in packet for s in o.srcs if s not in ids),default=0)
    upper = min((positions[x] for o in packet for x in consumers[o.dest] if x not in ids),default=len(rest))
    if lower>upper:
        return None
    rough = min(upper,max(lower,root-32+rng.randint(-12,12)))
    at = rng.choice((lower,upper,rng.randint(lower,upper),rough))
    return SSAProgram(rest[:at]+packet+rest[at:],prog.outputs)

def replica_move(prog, model_state, rng):
    bydest,consumers,hot,inputs = model_state
    aliased = defaultdict(list)
    for v,owner in inputs.items():
        aliased[owner].append(v)
    if rng.random()<.30:
        # Remove a copy by rerouting its whole consumer group to its producer.
        copies = [o for o in prog.ops if o.code=='copy' and o.dest in inputs]
        if not copies:
            return None
        o = rng.choice(copies)
        return SSAProgram([SSAOp(p.code,p.dest,tuple(o.srcs[0] if x==o.dest else x for x in p.srcs)) for p in prog.ops if p!=o],prog.outputs)
    targets = [o for o in prog.ops if any(x in inputs for x in o.srcs)]
    op = rng.choice(targets)
    x = rng.choice([x for x in op.srcs if x in inputs])
    owner = inputs[x]
    if rng.random()<.62:
        opts = [v for v in aliased[owner] if v<op.dest and v!=x]
        if not opts:
            return None
        alt = rng.choice(opts)
        ops = list(prog.ops)
        ops[op.dest-32] = SSAOp(op.code,op.dest,tuple(alt if s==x else s for s in op.srcs))
    else:
        # Restage an operand just before a packet of nearby uses.
        lo = max(32,x+1,op.dest-rng.choice((0,1,3,5)))
        hi = op.dest+rng.choice((0,1,3,5,9,16))
        fresh = 1000
        ops = []
        for p in prog.ops:
            if p.dest==lo:
                ops.append(SSAOp('copy',fresh,(x,)))
            if lo<=p.dest<=hi and p.code!='copy':
                p = SSAOp(p.code,p.dest,tuple(fresh if inputs.get(s)==owner else s for s in p.srcs))
            ops.append(p)
    return SSAProgram(ops,prog.outputs)

def main(args):
    rng = random.Random(args.seed)
    file = Path(args.output)
    src = Path(args.source).read_text()
    file.write_text(src)
    prog,_ = parse_ir_to_ssa(src)
    best = current = verify_and_score_ir(src)
    best_prog = prog
    mod = model(prog,tiles[args.tile])
    seen = set()
    accepted = 0
    begin = time.monotonic()
    i = 0
    while time.monotonic()-begin<args.seconds:
        i+=1
        if i%650==0:
            prog = best_prog
            mod = model(prog,tiles[args.tile])
            current = best
        if rng.random()<.26:
            trial = replica_move(prog,mod,rng)
            kind = 'replica'
        else:
            trial = packet_move(prog,mod,rng)
            kind = 'packet'
        if trial is None:
            continue
        trial = canonicalize_ssa(trial)
        key = tuple(trial.ops)
        if key in seen:
            continue
        seen.add(key)
        temp = 1.1 if i%1600<1200 else 2.2
        cutoff = min(best+8,current+1+int(temp*rng.expovariate(1)))
        ir,cost,exact = measure(trial,cutoff=cutoff,limit=.25)
        if ir:
            accepted += 1
            prog,current = trial,cost
            mod = model(prog,tiles[args.tile])
            if cost<best:
                best,best_prog = cost,prog
                file.write_text(ir)
                print('best',best,'traces',len(seen),'step',kind,'exact',exact,flush=True)
    print('done',best,'traces',len(seen),'accepted',accepted,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seed',type=int,default=377)
    p.add_argument('--seconds',type=float,default=130)
    main(p.parse_args())
