from search import *

def run(seconds, tile_index, kind, seed, restart=None):
    rng=random.Random(seed)
    tile=sorted(tiles,key=lambda x:max(x[3])-min(x[3]))[tile_index]
    root=Path(f'work/{kind}{tile_index}_{seed}')
    start=time.monotonic()
    best=10**9
    stats=Counter()
    seen={}
    if restart:
        import json
        flips,pos,loaded_routes=json.loads(Path(restart).read_text())
        flips=tuple(flips)
        routes={(v,s):r for v,s,r in loaded_routes}
    while time.monotonic()-start < seconds:
        if restart:
            restart=None
        else:
            flips=tuple(rng.randrange(2) for _ in range(3))
            old,new,pos=prepare(tile,flips,kind)
            routes={}
            if best < 10**9 and rng.random()<.75:
                flips,pos,routes=best_config
        old,new,_=prepare(tile,flips,kind)
        current=10**9
        for step in range(260):
            if time.monotonic()-start >= seconds: break
            p=pos.copy()
            r=routes.copy()
            new_flips=flips
            new_ops=new
            if step:
                change = rng.random()
                if change < .09:
                    f=rng.randrange(3)
                    new_flips=tuple(x^(f==i) for i,x in enumerate(flips))
                    _,new_ops,_=prepare(tile,new_flips,kind)
                    r={}
                elif change < .32:
                    op=rng.choice([o for o in new if any(s<32 for s in o.srcs)])
                    s=rng.choice([s for s in op.srcs if s<32])
                    r[op.dest,s]=rng.randrange(3)
                else:
                    offset=rng.choice([1,2,4,8,16,32,64])
                    k=rng.randrange(len(p))
                    p[k]+=rng.uniform(-offset,offset)
                    if change > .9:
                        p[rng.randrange(len(p))]+=rng.uniform(-offset,offset)
            q=schedule(old,new_ops,p,r)
            key=tuple(q.ops)
            if key in seen:
                score=seen[key]
                ir=None
            else:
                ir,score,exact=measure(q,limit=.35)
                stats['scored']+=1
                stats['exact']+=exact
                seen[key]=score
            if score<best and ir:
                best=score
                best_config=(new_flips,p,r)
                root.with_suffix('.ir').write_text(ir)
                import json
                root.with_suffix('.json').write_text(json.dumps([new_flips,p,[[v,s,d] for (v,s),d in r.items()]]))
                print(round(time.monotonic()-start,2),best,exact,new_flips,breakdown(ir),flush=True)
            temp=4.0*(.08**(step/259))
            if score<=current or rng.random()<math.exp((current-score)/temp):
                current=score
                flips,new,pos,routes=new_flips,new_ops,p,r
    print('done',best,dict(stats),flush=True)

if __name__=='__main__':
    run(float(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), *sys.argv[5:])
