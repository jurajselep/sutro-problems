"""Find a distinct rank-feasible (38,46,0) multigraph for the shared-map test."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

from isolated import audit
from replay import inspect

def component_sizes(edges):
    peers = {}
    for u,v,_ in edges:
        peers.setdefault(u,set()).add(v)
        peers.setdefault(v,set()).add(u)
    unseen = set(peers)
    sizes = []
    while unseen:
        fringe = [unseen.pop()]
        size = 0
        while fringe:
            size += 1
            nxt = peers[fringe.pop()] & unseen
            unseen -= nxt
            fringe.extend(nxt)
        sizes.append(size)
    return sorted(sizes)

attempts = Path(__file__).resolve().parents[2]
source = json.loads(next(attempts.glob('attempt_0262*/work/fresh_rank_only_counterexample.json')).read_text())
base = source['edges']
old_sizes = component_sizes(base)
pairs = [(i,j) for i,j in combinations(range(len(base)),2) if base[i][2] == base[j][2]]
rng = Random(390)
rng.shuffle(pairs)
for i,j in pairs:
    u,v,t = base[i]
    x,y,_ = base[j]
    if len({u,v,x,y}) != 4:
        continue
    for a,b in [(x,y),(y,x)]:
        new = base.copy()
        new[i],new[j] = (u,b,t),(a,v,t)
        sizes = component_sizes(new)
        if sizes == old_sizes:
            continue
        result = audit(new)
        if min(result['ranks'].values()) < 32:
            continue
        result['all_leaf_replay'] = inspect(new)
        assert result['all_leaf_replay']['violations']
        result.update(products=38,directions=46,frequent=0,component_sizes=sizes,
                      original_component_sizes=old_sizes)
        Path(__file__).with_name('rewired_counterexample.json').write_text(json.dumps(result,indent=2)+'\n')
        print('rewired (38,46,0):',sizes,dict(Counter(result['ranks'].values())),
              len(result['all_leaf_replay']['violations']),'triple violations')
        raise SystemExit
print('No different component-size profile passed one same-tag switch.')
