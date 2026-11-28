"""Check 664 with unrestricted exterior tiers and optional gate precedences."""
import argparse
from pathlib import Path
from search import Trace, WORK
from mandatory_graph import unrestricted_bound

p=argparse.ArgumentParser()
p.add_argument("--anchor",type=Path,default=WORK/"control.ir")
p.add_argument("--widths",default="12,18,24")
p.add_argument("--stride",type=int,default=3)
p.add_argument("--start",type=int,default=0)
p.add_argument("--end",type=int,default=137)
p.add_argument("--split",action="append",default=[])
a=p.parse_args()
trace=Trace(a.anchor.read_text())
for w in map(int,a.widths.split(",")):
    for lo in range(a.start,min(a.end,trace.m)-w+1,a.stride):
        hi=lo+w
        splits=[tuple(map(int,s.split(":"))) for s in a.split]
        active=[(x,y) for x,y in splits if lo<=x<hi and lo<=y<hi]
        if len(active)!=len(splits):
            continue
        floor,n=unrestricted_bound(trace,lo,hi)
        print(lo,hi,floor,n,flush=True)
        extra=[()]
        for x,y in active:
            extra=[prior+(edge,) for prior in extra for edge in ((x,y),(y,x))]
        for e in extra:
            if e:
                floor,n=unrestricted_bound(trace,lo,hi,e)
                print(lo,hi,floor,n,e,flush=True)
