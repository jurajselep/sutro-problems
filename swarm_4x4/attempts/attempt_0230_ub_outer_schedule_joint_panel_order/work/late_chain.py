"""Jointly retime the final C[3,1]/C[3,0] path and crossing B-stage users."""
import argparse
import json

from pairs import W,allocate
from cut_dual import Bounds,run

ap=argparse.ArgumentParser()
ap.add_argument('--limit',type=int,default=250)
ap.add_argument('--first',type=int,default=0)
ap.add_argument('--last',type=int,default=6)
args=ap.parse_args()

source = W.parents[1]/'attempt_0214_ub_outer_schedule_joint_panel_order/work/interleaved_anchor.order'
order = tuple(map(int,source.read_text().split()))
pos = {g:i for i,g in enumerate(order)}
bounds=Bounds(8)
primary={125,126,131,136}
extras=[
    {127,128,134,121,122,123,124},
    {127,129,130,121,122,123,124},
    {127,132,133,135,121,122,123,124},
    {109,127,128,134,121,122},
    {109,127,129,130,121,122},
    {109,127,132,133,135,121,122},
]
targets=[(68,126),(58,136)]
for extra in extras[args.first:args.last]:
    region=primary|extra
    lo=max(0,min(pos[g] for g in region)-4)
    hi=min(len(order),max(pos[g] for g in region)+5)
    floor,stats,pending,witness=run(order,region,targets,lo,hi,664,args.limit,bounds,True,True,True)
    print(dict(region=sorted(region),window=(lo,hi),root_floor=floor,pending=pending,**stats),flush=True)
    if witness:
        score,trace=witness
        score,ir=allocate(trace,wide=True)
        (W/'late_chain.json').write_text(json.dumps(dict(order=trace,score=score,
                                                    region=sorted(region),target=targets)))
        (W/'late_chain.ir').write_text(ir)
        break
print('CACHE',bounds.price.cache_info(),flush=True)
