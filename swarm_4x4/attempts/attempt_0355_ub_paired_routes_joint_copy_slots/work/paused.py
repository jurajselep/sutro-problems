"""Enumerate one or two paused reductions while coalescing a B-column copy."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
import argparse
import random
import time

from exchange import WORK, allocate, candidate, ea, make_case


def windows(case):
    a,b,root,readers,nodes,*_=case
    order=tuple(nodes)
    start=order.index(min(readers))
    end=order.index(max(readers))+1
    while end<len(order) and nodes[order[end]].code=='add':
        end+=1
    chains=defaultdict(list)
    root_of={}
    for v in order[start:end]:
        parents={root_of[s] for s in nodes[v].srcs if s in root_of}
        if v in readers:
            parent=v
        elif len(parents)==1:
            parent=next(iter(parents))
        else:
            return None
        root_of[v]=parent
        chains[parent].append(v)
    return order[:start],tuple(map(tuple,chains.values())),order[end:]


def paused(chains):
    # Finish at most two paused reduction suffixes after another chain begins.
    for original in permutations(chains):
        for count in (1,2):
            for paused_ids in combinations(range(len(chains)-1),count):
                menu=[[(k,split,later) for split in range(1,len(original[k]))
                       for later in range(k+1,len(chains))] for k in paused_ids]
                options=([(x,) for x in menu[0]] if count==1
                         else [(x,y) for x in menu[0] for y in menu[1]])
                for option in options:
                    fragments=list(original)
                    for k,split,after in option:
                        fragments[k]=original[k][:split]
                        fragments[after]+=original[k][split:]
                    yield tuple(v for part in fragments for v in part)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('paths',nargs='+',type=Path)
    ap.add_argument('--seconds',type=int,default=100)
    args=ap.parse_args()
    end=time.monotonic()+args.seconds
    menu=[]
    best=(667,0)
    seen=set()
    stats=Counter()
    for path in args.paths:
        for case in make_case(path):
            if case[2] not in range(28,32) or (parts:=windows(case)) is None:
                continue
            prefix,chains,suffix=parts
            for middle in sorted(set(paused(chains))):
                menu.append((path,case,prefix+middle+suffix))
    random.Random(355).shuffle(menu)
    stats['planned']=len(menu)
    for path,case,order in menu:
        if time.monotonic()>end:
            break
        stats['orders']+=1
        for p,eligible,raw,shrink,cuts in candidate(case,order):
            key=tuple(p.ops),eligible
            if key in seen:
                continue
            seen.add(key)
            loc,score,exact=allocate(p,cutoff=best[0]+1,eligible=eligible,time_limit=.35)
            stats[score if loc else 'bound or timeout']+=1
            if not loc or (score,-shrink)>=best:
                continue
            best=score,-shrink
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            hits=[(raw[i-32].dest,raw[i-32].code,raw[i-32].srcs) for i in eligible if loc[i]==1]
            detail=dict(seed=str(path),replicas=case[:3],readers=sorted(case[3]),span=case[6],
                        shrink=shrink,cuts=cuts,hits=hits,exact=exact,score=score,order=order)
            print({k:v for k,v in detail.items() if k!='order'},flush=True)
            (WORK/'paused.ir').write_text(ir)
            (WORK/'paused.txt').write_text(repr(detail)+'\n')
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    main()
