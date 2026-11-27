"""Search paired products straddling the incumbent's existing capture cuts."""
from near import *

def bridge(section):
    seed=INC
    boards=[
        ((60,61),(64,65),(60,72),(68,72),(70,74),(72,84),(74,79)),
        ((88,90),(94,95),(98,99),(90,98),(95,106),(99,102),(98,108)),
        ((113,115),(117,118),(115,130),(125,133),(130,135),(127,136)),
        ((138,139),(139,141),(138,145),(139,149),(149,150),
         (142,147),(147,154),(150,158),(159,158),(145,156)),
    ]
    index=int(section)
    pairs=[tuple(sorted(pair)) for pair in boards[index] if all(m in sources for m in pair)]
    rng=random.Random(900+index)
    seen=set()
    copy_dims={o.dest:seed.roots[o.dest] for o in seed.pg.ops if o.code=='copy'}
    for j in range(100000):
        pair=pairs[j%len(pairs)]
        a,b=pair
        indices=[owners[m] for m in pair]
        trees=tuple(rng.choice([-1]*9+list(range(15))) for _ in set(indices))
        holds=[[(rng.choice((0,0,0,0,0,90,190,390)),rng.random()<.60)
                for _ in range(3)] for _ in set(indices)]
        if j//len(pairs)<30:
            cuts=(a,b,(a+b)//2,a-1,b+1)
            cand=list(it.product(cuts,repeat=2))[j//len(pairs)%25]
            moves=(100*cand[0]-14,100*cand[1]+14)
            trees=(-1,)*len(set(indices))
            holds=[[(0,True)]*3 for _ in trees]
        else:
            moves=tuple(100*m+rng.choice((-590,-375,-210,-100,-10,0,10,100,210,375,590))
                        for m in pair)
        ar=rearrange(seed,pair,moves,trees,holds)
        low=min(a,b,min(moves)//100)-3
        high=max(a,b,max(moves)//100)+3
        rs={v for m in pair for v in sources[m]}
        if j%4==0:
            rs |= {r for d,r in copy_dims.items() if low<=d<=high}
        fp=(tuple((d,o.srcs) for _,d,o in ar),
            tuple(sum(100*o.dest<p for p,_,_ in ar) for o in seed.pg.ops if o.code=='copy'),
            tuple(sorted(rs)))
        if fp in seen:
            continue
        seen.add(fp)
        yield f'bridge_{section}_{j}',seed,ar,rs,low,high,dict(pair=pair,moves=moves,
                                                         trees=trees,delay=holds)

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    section,count,workers=sys.argv[1:]
    with Pool(int(workers)) as pool:
        for rec in pool.imap_unordered(run,it.islice(bridge(section),int(count))):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
