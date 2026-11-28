"""Which compact cover inequalities independently exclude all of the cap-444 rows?"""
from collections import Counter
import itertools
import subprocess
from pathlib import Path
import json
base = Path(__file__).resolve().parents[3]
binary = subprocess.check_output([base/'scripts/extremal-scan','--print-binary','joint-reserve'],text=True).strip()

def raw(cap, flag):
    text = subprocess.check_output([binary,'joint-reserve','cases',str(cap),flag],text=True)
    return [tuple(map(int,line.split())) for line in text.splitlines()]

def passes(row):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d=row
    h = max(120+c+(c+3)//4, 121 if p<40 else 120)
    v = {}
    for tier,b in [(4,4+m4),(9,r9+c-22)]:
        v[f'C{tier}'] = 2*h <= n0+b+32+2*d+4*p
        v[f'P{tier}'] = h <= b+n1+d+2*p
        v[f'H{tier}'] = 32+2*h <= c+2*(b+n0+d)+4*p
        v[f'X{tier}'] = 96+2*h <= c+t0+n0+2*b+2*p
        rhs = t0+b+32+2*p
        v[f'Y{tier}'] = 64+2*h <= rhs and (64+2*h < rhs or 2*h<=n0+b+32+4*p)
    return v

for cap in [443,444,445]:
    rows = raw(cap,'--rounded-covers')
    tests=[passes(r) for r in rows]
    kept = [r for r,v in zip(rows,tests) if all(v.values())]
    assert set(kept) == set(raw(cap,'--strict-incidence'))
    minimal=[]
    for k in range(1,11):
        for names in itertools.combinations(tests[0],k):
            if sum(all(t[n] for n in names) for t in tests) == len(kept):
                minimal.append(names)
        if minimal: break
    print(cap,len(rows),len(kept),'minimal subsets',minimal)
    print('passes singular', {n:sum(t[n] for t in tests) for n in tests[0]})
    if kept:
        print('per column', {n:dict(sorted(Counter(vals).items())) for n,vals in zip('c N0 N1 N4 M4 Q4 T0 P Q1 E4 R9 R16 R25 d'.split(), zip(*kept))})
        ranges=[]
        for c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d in kept:
            lower=max(120+c+(c+3)//4,121 if p<40 else 120)-2*p
            upper=min((n0+b+32+2*d)//2 for b in [4+m4,r9+c-22])
            upper=min(upper,4+m4+n1+d,r9+c-22+n1+d)
            ranges.append((p,lower,upper))
        print('D ranges on combined/paired covers',Counter(ranges))
