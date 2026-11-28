"""Failure-count caps for each tagged leaf when there are no near characters."""
from pathlib import Path
import json
files=Path(__file__).resolve().parent
cases=next(files.parents[1].glob('attempt_0193_*'))/'work/paired.jsonl'
inverse=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
def visible(f,t): return (f&t).bit_count()%2
def bad(t,l): return sum(1<<f for f in range(1,16) if visible(f,t) and not visible(inverse[f],l))
data=[]
for line in cases.read_text().splitlines():
 row=json.loads(line)
 if row['status'] not in ('OPTIMAL','FEASIBLE'): continue
 p,d,c,h,u,z,l,n,bs=row['case']
 caps={t:max((m.bit_count() for linear in range(16) if (m:=bad(t,linear))&~h==0),default=0) for t in range(1,16)}
 total=sum(caps[tag[0]]*m for tag,_,m in row['witness'] if len(tag)==1)
 data.append(dict(p=p,d=d,c=c,h=h,u=u,leaves=l,capacities=caps,max_leaf_events=max(caps.values()),witness_total_cap=total,universal_total_cap=max(caps.values())*l))
print(json.dumps(data,indent=2))
