"""Apply a second live-separator move to structurally distinct exact ties."""
from collections import Counter
import argparse
from hashlib import sha256
import json
import random

from pairs import W,N,packets,allocate
from cut_dual import Bounds,run

ap=argparse.ArgumentParser()
ap.add_argument('--count',type=int,default=18)
ap.add_argument('--windows',type=int,default=6)
ap.add_argument('--limit',type=int,default=75)
args=ap.parse_args()
rng=random.Random(230)
anchors = []
for name in ['split','delay','probe']:
    for line in (W/f'{name}.jsonl').read_text().splitlines():
        row=json.loads(line)
        if row['score']==665:
            anchors.append(row)
rng.shuffle(anchors)
anchors.sort(key=lambda r:-r['gain'])
selected=[]
seen=set()
for row in anchors:
    key=tuple(row['target_tags'][i][1] for i in range(len(row['target'])))
    if key in seen:
        continue
    seen.add(key)
    selected.append(row)
bounds=Bounds(8)
tested=set()
for index,row in enumerate(selected[:args.count]):
    order=tuple(row['order'])
    position={g:i for i,g in enumerate(order)}
    key=sha256(bytes(order)).hexdigest()[:10]
    print('ANCHOR',index,key,row['region'],row['spans'],flush=True)
    candidates=[]
    for s,region,target,_,first,last in packets(order):
        if s==row['shared'] and set(row['region'])==region:
            continue
        lo,hi=max(0,first-4),min(N,last+1+4)
        overlap = len(set(row['region']) & set(order[lo:hi]))
        if not overlap:
            continue
        rank=(-overlap, -len(target), last-first, rng.random())
        candidates.append((rank,s,region,target,lo,hi))
    for _,s,region,target,lo,hi in sorted(candidates)[:args.windows]:
        tag=(order[:lo],tuple(g for g in order[lo:hi] if g not in region),
             order[hi:],tuple(sorted(region)),tuple(target),
             sum(position[q]-position[p] for p,q in target))
        if tag in tested:
            continue
        tested.add(tag)
        floor,stats,pending,witness=run(order,region,target,lo,hi,664,args.limit,
                                        bounds,True,True,True)
        print(dict(anchor=key,shared=s,region=sorted(region),window=(lo,hi),
                   target=target,floor=floor,pending=pending,**stats),flush=True)
        if witness:
            score,trace=witness
            score,ir=allocate(trace,wide=True)
            (W/'reanchor.json').write_text(json.dumps(dict(order=trace,score=score,
                                          anchor=row,region=sorted(region),target=target)))
            (W/'reanchor.ir').write_text(ir)
            raise SystemExit
print('CACHE',bounds.price.cache_info(),flush=True)
