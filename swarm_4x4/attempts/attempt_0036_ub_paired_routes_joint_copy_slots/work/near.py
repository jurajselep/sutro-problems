"""Explore around measured ties, including delayed reductions within the pair."""
from panel import *

TIED = P/'shared_swap/incumbent_49_2_54_1_50_eager_5_3.ir'
ONE = P/'best_moved_incumbent.ir'
LATE = P/'full/incumbent_12_139_140_1091_anchored_10_0.ir'

def rearrange(seed, pair, moves, tree_ids, delays):
    owners={m:idx for idx,(muls,_,_) in seed.parts.items() for m in muls}
    affected=[seed.parts[owners[m]] for m in pair]
    addset={a for _,adds,_ in affected for a in adds}
    pos={o.dest:100*o.dest for o in seed.pg.ops}
    pos.update(zip(pair,moves))
    new={o.dest:o for o in seed.pg.ops if o.code=='mul' or
         (o.code=='add' and o.dest not in addset)}
    for q,((muls,adds,_),tree,delay) in enumerate(zip(affected,tree_ids,delays)):
        if tree<0:
            srcs=[seed.ops[a].srcs for a in adds]
        else:
            vals=muls+adds
            srcs=[(vals[i],vals[j]) for i,j in ea.ALL_15_TREES[tree]]
        for a,args,(gap,anchor) in zip(adds,srcs,delay):
            # Every former or new addition may be held until a specified gap.
            start=max(pos[s] for s in args)+2+q
            if anchor:
                start=max(start,pos[a])
            pos[a]=start+gap
            new[a]=ea.SSAOp('add',a,args)
    return sorted((pos[d],d,o) for d,o in new.items())

def cases(section):
    if section=='shared':
        seed=Seed(TIED.read_text())
        specs=[((49,54),[3,29,30]),((48,50),[2,25,26]),
               ((49,52),[1,3,22,29]),((50,52),[1,2,22,25]),
               ((54,56),[1,3,21,30])]
    elif section=='first':
        seed=Seed(ONE.read_text())
        specs=[((37,41),[2,24,27]),((39,44),[3,28,31]),
               ((34,46),[0,16,19]),((35,42),[1,20,23]),
               ((37,48),[2,24,26]),((39,49),[3,28,29,30])]
    else:
        seed=Seed(LATE.read_text())
        x={(tuple(seed.roots[v] for v in o.srcs)):o.dest for o in seed.pg.ops if o.code=='mul'}
        specs=[(tuple(x[sources[m]] for m in pair),sorted({v for m in pair for v in sources[m]}))
               for pair in [(139,141),(139,138),(149,150),(149,145),(159,158)]]
    owners={m:idx for idx,(muls,_,_) in seed.parts.items() for m in muls}
    specs=[(pair,rs) for pair,rs in specs if owners[pair[0]]!=owners[pair[1]]]
    rng=random.Random(360+len(section))
    seen=set()
    for j in range(99999):
        pair,roots=specs[j%len(specs)]
        a,b=pair
        i=j//len(specs)
        if i<81:
            dd=(0, -18, 18, -95, 95, -185,185,-285,285)
            da,db=dd[i//9],dd[i%9]
            trees=(-1,-1)
            hold=[[(0,True)]*3]*2
        else:
            dd=(-275,-190,-95,-18,0,0,18,95,190,275)
            da,db=rng.choice(dd),rng.choice(dd)
            trees=tuple(rng.choice([-1]*15+list(range(15))) for _ in range(2))
            hold=[]
            for owner in range(2):
                delay=[]
                for k in range(3):
                    off=rng.choice((0,0,0,0,0,88,188,288,488))
                    anchored=rng.random()<(0.82 if k==2 else 0.52)
                    delay.append((off,anchored))
                hold.append(delay)
        moves=(100*a+da,100*b+db)
        ar=rearrange(seed,pair,moves,trees,hold)
        lo=min(a,b)-4
        hi=max(a,b)+5
        if i%11==7:
            rs=set(roots)|{seed.roots[v] for p,_,o in ar if lo<=p/100<=hi
                           and o.code=='mul' for v in o.srcs if seed.roots[v]<16}
        else:
            rs=set(roots)
        fp=(tuple((d,o.srcs) for _,d,o in ar),
            tuple(sum(100*o.dest<p for p,_,_ in ar) for o in seed.pg.ops if o.code=='copy'),
            tuple(sorted(rs)))
        if fp in seen:
            continue
        seen.add(fp)
        yield f'near_{section}{j}',seed,ar,rs,lo,hi,dict(pair=pair,moves=moves,trees=trees,delay=hold)

def run(case):
    key,seed,ar,rs,lo,hi,desc=case
    status,bound,ir=allocate(seed,ar,rs,lo,hi,666,'single')
    row=dict(key=key,status=status,bound=bound,roots=sorted(rs),**desc)
    if ir:
        p=W/f'{key}.ir'
        p.write_text(ir)
        row.update(score=ea.verify_and_score_ir(ir),file=str(p))
    return row

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    section,count,workers=sys.argv[1:]
    with Pool(int(workers)) as pool:
        for rec in pool.imap_unordered(run,it.islice(cases(section),int(count))):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
