"""Finite projection using the proved scalar endpoint and character cuts."""
import json
from pathlib import Path
w=Path(__file__).resolve().parent
raw=next(w.parent.parent.glob('attempt_0175_*/work/frontier.json'))
r=next(r for r in json.loads(raw.read_text())['caps'] if r['cap']==448)
groups=sorted({(x['products'],x['frequent'],d) for x in r['groups'] for d in range(x['distinct_min'],1+x['distinct_max'])})
for p,c,d in groups:
  keep=[]
  for b in range(2*c,2*p-d+1):
    n=2*p-d-b
    for z in range(d-n+1):
      for h in range(16):
        for u in range(16-h):
          slack=4*d+8*p-(480+2*h+u+2*b+c+8*z)
          if slack<0:continue
          f=(2+b)*u-(c*max(0,u-1) if slack==0 else 0)
          if f<(d-n-z)*max(0,2-h):continue
          if h==2 and 224>7*n+4*f:continue
          if h==3 and 32>n+f:continue
          if h==4 and b==u==0 and n<32 and 320>4*(d-n)+9*n:continue
          keep.append((b,z,h,u,slack))
  print((p,c,d), len(keep),keep[:3])
