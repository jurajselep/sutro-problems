"""Move two leaves of one reduction together, exploring its local frontier."""
from near import *

def within(section):
    seed=Seed((ONE if section=='first' else LATE).read_text())
    active=(0,1,2,3) if section=='first' else (12,13,14,15)
    rng=random.Random(406+len(section))
    seen=set()
    for j in range(100000):
        out=rng.choice(active)
        muls,adds,_=seed.parts[out]
        a,b=pair=tuple(sorted(rng.sample(muls,2)))
        da,db=[rng.choice((-295,-195,-95,-15,0,0,15,95,195,295)) for _ in pair]
        moves=(100*a+da,100*b+db)
        trees=(-1,) if j%5==0 else (rng.randrange(15),)
        holds=[[(rng.choice((0,0,0,0,0,90,190)),rng.random()<.5) for _ in range(3)]]
        # Apply both leaf moves while rebuilding the common tree once.
        ar=rearrange(seed,pair,moves,trees,holds)
        lo=min(a,b)-4
        hi=max(a,b)+5
        rs={seed.roots[v] for m in pair for v in seed.ops[m].srcs}
        if j%13==1:
            rs |= {seed.roots[v] for m in muls for v in seed.ops[m].srcs}
        fp=(tuple((d,o.srcs) for _,d,o in ar),
            tuple(sum(100*o.dest<p for p,_,_ in ar) for o in seed.pg.ops if o.code=='copy'),
            tuple(sorted(rs)))
        if fp in seen:
            continue
        seen.add(fp)
        yield f'within_{section}{j}',seed,ar,rs,lo,hi,dict(pair=pair,moves=moves,
                                                         trees=trees,delay=holds,out=out)

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    section,count,workers=sys.argv[1:]
    with Pool(int(workers)) as pool:
        for rec in pool.imap_unordered(run,it.islice(within(section),int(count))):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
