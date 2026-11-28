"""Combine adjacent exchanges whose separate prices land nearest the cutoff."""
import itertools
import sys
import search as s

windows=[51,36,108,105,102,84,29,11,10,106,31]
mode=sys.argv[1]
jobs=[]
if mode=="pairs":
    for a,b in itertools.combinations(windows,2):
        if a==b+1 or b==a+1:
            continue
        order=list(s.BASE)
        for i in (a,b):
            order[i:i+2]=reversed(order[i:i+2])
        if not s.legal(order):
            continue
        b0,e,reads=s.model(order)
        v,_=s.priced(s.p0,b0,e,reads)
        bound=float(v.sum()-s.p0@s.CAP)
        if bound<=664:
            jobs.append((a not in (51,36,108), b not in (51,36,108),bound,a,b,order))
    print("compound quick screens surviving",len(jobs),flush=True)
    for j,(*stats,order) in enumerate(sorted(jobs)):
        print("compound",j,stats,flush=True)
        s.search(order,30000+j,60)
else:
    for i in (51,36,108,105):
        order=list(s.BASE)
        order[i:i+2]=reversed(order[i:i+2])
        s.search(order,20000+i,80,665)
