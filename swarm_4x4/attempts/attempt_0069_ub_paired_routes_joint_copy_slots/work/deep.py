"""Tighten orders whose first master left the interval [664, 665] open."""
import json
import sys
import search as s

orders=[]
for idx,line in enumerate((s.W/"pairs.log").read_text().splitlines()):
    if line.startswith("compound ") and not line.startswith("compound quick"):
        fields=line.split(maxsplit=2)
        import ast
        _,_,_,a,b=ast.literal_eval(fields[2])
        q=list(s.BASE)
        for i in (a,b):
            q[i:i+2]=reversed(q[i:i+2])
        orders.append((30000+int(fields[1]),q))
scanned=json.loads((s.W/"shortlist.json").read_text())
by_id=dict(orders)
lines=(s.W/"rank.log").read_text().splitlines()+(s.W/"pairs.log").read_text().splitlines()
jobs=set()
for line in lines:
    if line.startswith("master "):
        _,label,_,iters,_,lb,_,ub,*_=line.split()
        if float(lb)<=664 and float(ub)<=665.01:
            jobs.add(int(label))
for label in sorted(jobs):
    q=by_id[label] if label in by_id else scanned[label][2]
    s.search(q,label+50000,180)
