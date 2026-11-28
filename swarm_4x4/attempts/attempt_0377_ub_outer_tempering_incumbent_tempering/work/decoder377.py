"""Synthesize shared signed reductions directly to the four exterior outputs."""
import argparse
from collections import defaultdict
from fused377 import *

def make_decoder(tile, flips, kind, rng, share_weight, time_weight, slack):
    old,new,p = prepare(tile,flips,kind)
    pmap = dict(zip((o.dest for o in new),p))
    first_mul = next(i for i,o in enumerate(new) if o.code=='mul')
    last_mul = max(i for i,o in enumerate(new) if o.code=='mul')
    products = new[first_mul:last_mul+1]
    mul_ids = {o.dest for o in products}
    core = {o.dest:o for o in new[last_mul+1:]}
    inside = set(tile[3])
    outputs = [base.outputs[4*i+j] for i,j in it.product(tile[0],tile[2])]
    exterior = {o.dest:o for o in old}
    leaves = mul_ids.copy()
    removed = set()
    def expand(v,sign,terms):
        if v in mul_ids:
            terms[v]+=sign
            return
        if v in core:
            o = core[v]
        else:
            o = exterior[v]
            if o.code == 'mul':
                leaves.add(v)
                terms[v]+=sign
                return
            removed.add(v)
        a,b = o.srcs
        expand(a,sign,terms)
        expand(b,-sign if o.code=='sub' else sign,terms)
    forms = []
    for out in outputs:
        terms = Counter()
        expand(out,1,terms)
        assert set(terms.values()) <= {-1,1}
        forms.append(dict(terms))
    old = [o for o in old if o.dest not in removed]
    new = new[:last_mul+1]
    estimate = {v:pmap[v] if v in mul_ids else v for v in leaves}
    stamp = dict(estimate)
    next_id = 500
    while any(forms):
        pairs = defaultdict(list)
        for i,form in enumerate(forms):
            for a,b in it.combinations(sorted(form),2):
                sa,sb = form[a],form[b]
                signature = (a,b,sa*sb)
                pairs[signature].append((i,sa))
        def score(entry):
            (a,b,_),use = entry
            return (share_weight*(len(use)-1) 
                    - time_weight*(max(stamp[a],stamp[b])+abs(stamp[a]-stamp[b])*.5)
                    + rng.expovariate(1))
        sig, use = max(pairs.items(),key=score)
        a,b,rel = sig
        core_sign = 1
        if rel==-1 and sum(sign for _,sign in use)<0:
            a,b=b,a
            core_sign=-1
        last = [i for i,_ in use if len(forms[i])==2]
        if last:
            i = last[0]
            if rel==1 and forms[i][a]==-1:
                return None
            if rel==-1 and forms[i][a]==-1:
                a,b=b,a
                core_sign=-core_sign
            v = outputs[i]
        else:
            v = next_id
            next_id += 1
        op = 'add' if rel==1 else 'sub'
        new.append(SSAOp(op,v,(a,b)))
        stamp[v] = max(stamp[a],stamp[b])+.01
        pmap[v] = stamp[v] + rng.uniform(0,slack)
        for i,sign in use:
            form = forms[i]
            del form[a],form[b]
            final_sign = sign*core_sign
            if form:
                form[v] = final_sign
            elif outputs[i] != v or final_sign!=1:
                return None
    # Exterior products have fixed positions. Propagate their availability
    # through every new node before using the shared insertion helper.
    start = {o.dest:o.dest for o in old}
    for o in new:
        start[o.dest] = max(start.get(s,-50) for s in o.srcs)+.001
        pmap[o.dest] = max(pmap[o.dest],start[o.dest])
    return old,new,[pmap[o.dest] for o in new]

def main(args):
    rng = random.Random(args.seed)
    tile = tiles[args.tile]
    begin = time.monotonic()
    best = args.cap
    tries = valid = 0
    rejected = 0
    seen = set()
    lead = None
    while time.monotonic()-begin < args.seconds:
        tries+=1
        if lead and rng.random()<.75:
            old,new,p,routes = lead
            p = p[:]
            routes = routes.copy()
            for idx in rng.sample(range(len(new)),rng.choice((1,1,2,3,5))):
                op = new[idx]
                p[idx] += rng.choice((-12,-5,-2,-1,1,2,5,12))
                for s in op.srcs:
                    if s<32 and rng.random()<.1:
                        routes[op.dest,s] = rng.randrange(3)
            lower = {o.dest:o.dest for o in old}
            # The new order is a dependency order.
            for i,o in enumerate(new):
                lower[o.dest] = max(lower.get(s,-50) for s in o.srcs)+.001
                p[i] = max(p[i],lower[o.dest])
        else:
            flips = tuple(rng.randrange(2) for _ in range(3))
            kind = rng.choice(('winograd','winograd_transpose','strassen','strassen_transpose'))
            plan = make_decoder(tile,flips,kind,rng,rng.choice((2,4,6,9,15)),rng.choice((.02,.06,.14,.25)),rng.choice((0,5,12)))
            if plan is None:
                rejected+=1
                continue
            old,new,p = plan
            routes = {}
        prog = schedule(old,new,p,routes)
        key = tuple(prog.ops)
        if key in seen:
            continue
        seen.add(key)
        valid+=1
        ir,cost,exact = measure(prog,cutoff=best+1,limit=.25)
        if ir:
            lead = old,new,p,routes
            if cost < best:
                best = cost
                Path(args.prefix+'.ir').write_text(ir)
                print('best',best,'traces',valid,'exact',exact,'decode_ops',len(new),flush=True)
    print('done',best,'traces',valid,'generated',tries,'negative_or_duplicate_final',rejected,flush=True)

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('tile',type=int)
    parser.add_argument('prefix')
    parser.add_argument('--seed',type=int,default=377)
    parser.add_argument('--seconds',type=float,default=80)
    parser.add_argument('--cap',type=int,default=820)
    main(parser.parse_args())
