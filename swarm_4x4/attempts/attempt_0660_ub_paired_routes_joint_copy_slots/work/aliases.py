"""Screen reassignment of hybrid operand reads to already produced aliases."""
import argparse
from collections import Counter
from probe import *
from search import fingerprint,load_ir

def alternative_routes(data):
    ops,hints,out=data
    root=list(range(32))
    aliases=[[u] for u in root]
    moves=[]
    for v,(op,src) in enumerate(ops,32):
        if not hints[v]:
            for j,u in enumerate(src):
                if root[u] is not None:
                    for alias in aliases[root[u]]:
                        if alias!=u:moves.append((v,j,alias))
        r=root[src[0]] if op=='copy' else None
        root.append(r)
        if r is not None:aliases[r].append(v)
    return moves

def apply(data,moves):
    ops,hints,out=data
    ops=list(ops)
    keys=set()
    for v,j,other in moves:
        if (v,j) in keys:return None
        keys.add((v,j))
        op,src=ops[v-32]
        ops[v-32]=(op,(*src[:j],other,*src[j+1:]))
    needed=set(out)
    for v in reversed(range(32,len(hints))):
        if v in needed:needed.update(ops[v-32][1])
    active=[i for i in range(32,len(hints)) if i in needed]
    new_id={v:i for i,v in enumerate([*range(32),*active])}
    return ([(ops[v-32][0],tuple(new_id[u] for u in ops[v-32][1])) for v in active],
            [*hints[:32],*[hints[v] for v in active]],[new_id[v] for v in out])

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--seeds',nargs='+',required=True)
    p.add_argument('--up-to',type=int,default=3)
    p.add_argument('--seed-limit',type=int,default=14)
    p.add_argument('--baseline',type=int,default=718)
    p.add_argument('--shortlist',type=int,default=40)
    p.add_argument('--label',default='aliases')
    args=p.parse_args()
    t=perf_counter()
    seeds=[]
    for name in args.seeds:
        path=Path(name)
        seeds.extend([load_ir(path)] if path.suffix=='.ir' else json.loads(path.read_text()))
    evaluate=packing()
    setup=perf_counter()-t
    t=perf_counter()
    seen=set()
    keep=[]
    stats=Counter()
    minima={}
    for data in seeds[:args.seed_limit]:
        routes=alternative_routes(data)
        for count in range(1,args.up_to+1):
            for moves in combinations(routes,count):
                trial=apply(data,moves)
                if trial is None:
                    stats['conflict']+=1
                    continue
                key=fingerprint(trial)
                if key in seen:
                    stats['cache_hit']+=1
                    continue
                seen.add(key)
                floor=evaluate(lives(trial))
                minima[count]=min(minima.get(count,10**7),floor)
                if floor>=args.baseline:
                    stats['pruned']+=1
                    continue
                keep.append((floor,len(seen),trial))
    screen=perf_counter()-t
    keep.sort(key=lambda row:row[:2])
    print(dict(setup_seconds=setup,screen_seconds=screen,unique=len(seen),unique_per_second=len(seen)/screen,
               minima=minima,**stats),flush=True)
    best=args.baseline
    checks=0
    symbolic_seconds=0
    t=perf_counter()
    finalists=keep[:args.shortlist]
    (w/(args.label+'-seeds.json')).write_text(json.dumps([data for _,_,data in finalists]))
    for floor,_,trial in finalists:
        if floor>=best:break
        _,hint=allocate(trial,1)
        exact_score,addr=exact(trial,hint)
        assert floor<=exact_score
        ir=render(trial,addr)
        s=perf_counter()
        assert score_4x4(ir)==exact_score
        symbolic_seconds+=perf_counter()-s
        checks+=1
        print(dict(floor=floor,exact=exact_score),flush=True)
        if exact_score<best:
            best=exact_score
            (w/(args.label+'.ir')).write_text(ir)
    print(dict(best=best,full_checks=checks,full_seconds=perf_counter()-t,symbolic_seconds=symbolic_seconds),flush=True)

if __name__=='__main__':main()
