from pathlib import Path
from itertools import combinations
from collections import Counter
import json
w=Path(__file__).resolve().parent
inv=json.loads(next(w.parents[1].glob('attempt_0167*/work/replay.json')).read_text())['inverse']
F=range(1,16)
seen=[sum(1<<f for f in F if (f&t).bit_count()%2) for t in range(16)]
ok=[sum(1<<f for f in F if (l&inv[f]).bit_count()%2) for l in range(16)]
fails=[[a&~b for b in ok] for a in seen]
masks=[sum(1<<f for f in H) for H in combinations(F,5)]
compatible={h:[t for t in F if any(not (b&~h) for b in fails[t])] for h in masks}
groups=Counter((len(ts),sum(not (h&sum(1<<f for f in F if seen[f]&sum(1<<t for t in ts))) for _ in [])) for h,ts in compatible.items())
full=[h for h,ts in compatible.items() if all(any(seen[t]>>f&1 for t in ts) for f in F)]
print('eligible sizes',Counter(map(len,compatible.values())),'full rank',len(full))
print('full size counts',Counter(len(compatible[h]) for h in full))
print('full first',full[:20])
