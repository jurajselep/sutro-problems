"""Systematically change both result emission gaps in the measured panels."""
from near import *

def release(which):
    if which=='shared':
        seed=Seed(TIED.read_text())
        cases=[
            ((49,54),(1,2),[3,29,30],(57,71)),
            ((50,52),(1,2),[1,2,22,25],(57,71)),
            ((51-1,48),(1,2),[2,25,26],(57,71)),
        ]
    elif which=='first':
        seed=Seed(ONE.read_text())
        cases=[
            ((37,41),(0,3),[2,24,27],(38,54)),
            ((39,44),(0,3),[3,28,31],(38,54)),
            ((37,50),(0,1),[2,24,25],(38,52)),
        ]
    else:
        raise ValueError(which)
    seen=set()
    for a,b in it.product((-100,0,100),repeat=2):
        for pair,outputs,rs,(lo,hi) in cases:
            if any(seed.ops[m].code!='mul' for m in pair):
                continue
            owners={m:i for i,(ms,_,_) in seed.parts.items() for m in ms}
            outputs=tuple(owners[m] for m in pair)
            if outputs[0]==outputs[1]:
                continue
            base=rearrange(seed,pair,(100*pair[0]+a,100*pair[1]+b),
                           (-1,-1),[[(0,True)]*2+[(0,False)]]*2)
            p={d:t for t,d,_ in base}
            final={seed.parts[i][1][-1] for i in outputs}
            f1,f2=sorted(final)
            opts=[]
            for f in (f1,f2):
                t=p[f]
                opts.append([t]+[100*j+18 for j in range(t//100,hi+1)
                                 if t<100*j+18 and j<=t//100+9])
            for i,j in it.product(*opts):
                ar=sorted((i if d==f1 else j if d==f2 else t,d,o) for t,d,o in base)
                fp=(tuple((d,o.srcs) for _,d,o in ar),
                    tuple(sum(100*o.dest<t for t,_,_ in ar) for o in seed.pg.ops if o.code=='copy'),
                    tuple(rs))
                if fp in seen:
                    continue
                seen.add(fp)
                key=f'release_{which}_{len(seen)}'
                yield key,seed,ar,set(rs),min(pair)-4,max(hi,max(pair)+5),dict(
                    pair=pair,product_shift=[a,b],release=[i,j],outputs=outputs)

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    which,n=sys.argv[1:]
    with Pool(1) as pool:
        for rec in pool.imap_unordered(run,it.islice(release(which),int(n))):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
