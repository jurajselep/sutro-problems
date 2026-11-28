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
 hist[key][(Q,A)] += 1
print({k:len(v) for k,v in hist.items()})
