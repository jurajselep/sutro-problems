from itertools import combinations
from collections import defaultdict, Counter
import json
from pathlib import Path
archive = next(Path('../').glob('attempt_0167*/work/replay.json'))
inv = json.loads(archive.read_text())['inverse']
def hits(x, y): return (x & y).bit_count() % 2
S = [sum(1<<f for f in range(1,16) if hits(f,t)) for t in range(16)]
I = [sum(1<<f for f in range(1,16) if hits(inv[f],t)) for t in range(16)]
p = int.bit_count
summary = defaultdict(lambda: [0,0,0,0,0,0])
hist = defaultdict(Counter)
for M in combinations(range(1,16),4):
 H = sum(1<<f for f in M)
 ts = [t for t in range(1,16) if any(S[t] & ~(H|v) == 0 for v in I)]
 A = 65534 & ~sum(1<<f for f in range(1,16) if any(hits(f,t) for t in ts))
 Q = sum(1<<f for f in range(1,16) if sum(hits(f,t) for t in ts)==2)
 L = max(p(Q & S[t]) for t in [0,*ts])
 key = p(A),p(Q)
 for t in range(16):
  for k, i in enumerate(I):
   F = S[t] & ~(H|i)
   excess = p(Q&S[t])+2*p(A&S[t])-L
   if not F:
    assert excess <= 0
    continue
   z = summary[key]
   z[0] = max(z[0], (excess+p(F)-1)//p(F))
   z[1] = max(z[1], (p(Q&S[t])-L+p(F)-1)//p(F))
   z[2] = max(z[2], p(A&S[t])-p(F))
   z[3] = max(z[3], p(Q&S[t])-L-p(F&Q))
   z[4] = max(z[4], p(A&S[t])-p(F&A))
   z[5] = max(z[5], p(Q&S[t])+2*p(A&S[t])-L-2*p(F&A)-p(F&Q))
   hist[key][(p(A&S[t]),p(Q&S[t]),p(F))] += 1
print(dict(summary))
for k,v in hist.items():
 print(k, sorted({(a,q):min(f for aa,qq,f in v if (aa,qq)==(a,q)) for a,q,_ in v}.items()))
