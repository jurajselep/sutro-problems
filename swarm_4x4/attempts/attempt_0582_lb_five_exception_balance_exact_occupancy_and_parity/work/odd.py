from pathlib import Path
from itertools import combinations
import sys,json
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0567*/work'))))
from parity import equations,separating_bit
cases=[]
for r in json.loads((w/'masks.json').read_text()):
    exc=r['exc']; witnesses=[]
    for ns in combinations(exc,2):
        hs=[s for s in exc if s not in ns]
        cols,rhs=equations(hs,list(ns)); k=separating_bit(cols,rhs)
        witnesses.append([ns,k])
    cases.append(dict(exc=exc,orbit=r['orbit'],witnesses=witnesses))
(w/'odd.json').write_text(json.dumps(cases))
print('parity alone excludes',sum(r['orbit']*sum(bool(k) for ns,k in r['witnesses']) for r in cases))
print([(r['exc'],[ns for ns,k in r['witnesses'] if k is None]) for r in cases if any(k is None for ns,k in r['witnesses'])])
