"""Replay the selected masks and verify physical tier/copy capacities."""
from collections import Counter
import json
from pathlib import Path
import sys

import numpy as np

from bridge506 import constraints
from search_scipy import Model, N, W, ea
from semantic_scout import Trace

tag = 'lp9_9'
path = W/f'{tag}_order.ir'
trace = Trace(path)
model = Model(path, Counter({i:2 for i in range(113)}))
assert constraints(model,trace,trace.order,('A',3,3),('B',3,0),
                   ('C',13,8),('C',12,8),('C',13,15),'partial-first',0,2,'product',0)
routes = json.loads((W/f'{tag}_routes.json').read_text())
assert sorted(row['root'] for row in routes) == list(range(N))
for entry in routes:
    root, tiers = entry['root'], np.array(entry['tiers'],np.uint8)
    a,b = model.birth[root],model.last[root]+1
    assert len(tiers)==b-a
    assert np.all((tiers&model.need[root,a:b])==model.need[root,a:b])
    assert not np.any(tiers&model.ban[root,a:b])
    model.add(root,tiers)
assert np.all(model.matrix()[N:] @ np.ones(N) <= model.cap)
text = model.emit(model.columns)
assert ea.verify_and_score_ir(text)==sum(model.costs)==665
Path(sys.argv[1]).write_text(text)
