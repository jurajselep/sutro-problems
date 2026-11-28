"""Identify roots whose tight dual histories can actually buy a copy."""
import json
from collections import Counter
from pathlib import Path

import numpy as np

from replica_intervals import parse

base, arithmetic, _, outputs, _ = parse('work/control.ir')
dual = json.loads(Path('work/dual.json').read_text())
scale = dual['cost_scale']
prices = np.zeros((2 * len(arithmetic) + 2, 7), dtype=np.int64)
for cut, tier, rent in dual['prices']:
    prices[cut, tier - 1] = rent
starts = {i: 0 for i in range(32)}
starts.update({i: 2 * j + 2 for j, (_, _, i, _) in enumerate(arithmetic)})
serial = {base[i].root: i for i in starts}
reads = {i: Counter() for i in starts}
for j, srcs in enumerate([src for _, _, _, src in arithmetic] + [outputs]):
    for src in srcs:
        reads[serial[base[src].root]][2 * j + 1] += 1

masks = np.arange(1, 128)
cheapest = np.array([int(mask & -mask).bit_length() for mask in masks.tolist()])
occupied = (masks[:, None] & (1 << np.arange(7))) != 0
area = prices @ occupied.T
inf = 10**9
added = masks[None, :] & ~masks[:, None]
counts = np.array([i.bit_count() for i in range(128)])[added]
lowest = np.array([(i & -i).bit_length() for i in range(128)])
source = cheapest[:, None]
gap = scale * np.where(added, np.minimum(
    source + (counts - 1) * np.minimum(source, lowest[added]),
    source + counts), 0)
drop = np.where(added, inf, 0)
tight = {}
for i, start in starts.items():
    root = base[i].root
    last = max(reads[i])
    node = {t: area[t] + scale * reads[i][t] * cheapest for t in range(start, last + 1)}
    prefix = {start: np.where(occupied.sum(axis=1) == 1, node[start], inf)}
    for t in range(start + 1, last + 1):
        edge = gap if t % 2 else drop
        prefix[t] = node[t] + (prefix[t - 1][:, None] + edge).min(axis=0)
    budget = int(prefix[last].min())
    assert budget == dual['budgets'][str(i)]
    suffix = np.zeros(127, dtype=np.int64)
    purchases = {}
    for t in range(last, start, -1):
        edge = gap if t % 2 else drop
        rest = edge + (node[t] + suffix)[None, :]
        if t % 2:
            rows, cols = np.where((prefix[t - 1][:, None] + rest == budget) & (added != 0))
            if len(rows):
                purchases[t // 2] = list(zip((rows + 1).tolist(), (cols + 1).tolist()))
        suffix = rest.min(axis=1)
    if purchases:
        tight[root] = purchases

Path('work/tight_gaps.json').write_text(json.dumps(tight) + '\n')
print('Copy-eligible arithmetic roots and gaps:',
      {r: sorted(gaps) for r, gaps in tight.items() if r >= 32})
print('Copy-eligible inputs and gaps:', {r: len(gaps) for r, gaps in tight.items() if r < 32})
