"""Free a complete late cut rather than keeping its other arithmetic ordered."""
import argparse
import json
from pairs import W,N,identity,allocate
from cut_dual import Bounds,run

ap=argparse.ArgumentParser()
ap.add_argument('--limit',type=int,default=240)
ap.add_argument('--first',type=int,default=0)
ap.add_argument('--last',type=int,default=4)
ap.add_argument('--anchor',choices=['dispatch','split'])
args=ap.parse_args()
bounds=Bounds(8)
anchor=json.loads((W/'split.json').read_text())
orders=[('dispatch',identity),('split',tuple(anchor['order']))]
windows=[
    (range(123,137),[(68,126),(58,136)]),
    (range(122,136),[(68,126),(62,134)]),
    (range(109,123),[(7,114),(38,122)]),
    (range(99,113),[(74,107),(32,110)]),
]
for tag,order in orders:
    if args.anchor and tag!=args.anchor:
        continue
    pos={g:i for i,g in enumerate(order)}
    for gates,targets in windows[args.first:args.last]:
        region=set(gates)
        lo,hi=min(pos[g] for g in region),max(pos[g] for g in region)+1
        result=run(order,region,targets,lo,hi,664,args.limit,bounds,True,True,True)
        floor,stats,pending,witness=result
        print(dict(region=sorted(region),window=(lo,hi),anchor=tag,root_floor=floor,
                   pending=pending,**stats),flush=True)
        if witness:
            score,trace=witness
            score,ir=allocate(trace,wide=True)
            (W/'free_cut.json').write_text(json.dumps(dict(order=trace,score=score,
                                                       region=sorted(region),target=targets)))
            (W/'free_cut.ir').write_text(ir)
            raise SystemExit
print('CACHE',bounds.price.cache_info(),flush=True)
