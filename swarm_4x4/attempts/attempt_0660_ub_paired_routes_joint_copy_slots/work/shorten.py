"""Remove input routes whose intervals carry Winograd block operands."""
import argparse
from collections import Counter
from search import bake,fingerprint,load_ir
from probe import *

def candidates(data):
    ops,hints,out=data
    roots=list(range(32))
    for op,src in ops:
        roots.append(roots[src[0]] if op=='copy' else None)
    block_roots={roots[u] for v,(_,src) in enumerate(ops,32) if not hints[v]
                 for u in src if roots[u] is not None}
    return [v for v,(op,src) in enumerate(ops,32) if op=='copy' and roots[v] in block_roots]

def bypass(data,removed):
    ops,hints,out=data
    old_to_new=list(range(32))
    new_ops=[]
    new_hints=hints[:32]
    for v,(op,src) in enumerate(ops,32):
        operands=tuple(old_to_new[u] for u in src)
        if v in removed:
            assert op=='copy'
            old_to_new.append(operands[0])
        else:
            old_to_new.append(32+len(new_ops))
            new_ops.append((op,operands))
            new_hints.append(hints[v])
    return new_ops,new_hints,[old_to_new[v] for v in out]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--seeds',nargs='+',required=True)
    p.add_argument('--up-to',type=int,default=3)
    p.add_argument('--seed-limit',type=int,default=20)
    p.add_argument('--baseline',type=int,default=725)
    p.add_argument('--shortlist',type=int,default=40)
    p.add_argument('--label',default='bypass')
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
        route=candidates(data)
        for count in range(1,args.up_to+1):
            for ids in combinations(route,count):
                trial=bypass(data,ids)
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
