"""Check per-root copy-route price lower bounds on the frozen arithmetic DAG."""
from collections import Counter, defaultdict
import json
from pathlib import Path

import numpy as np

from tier_flow import parse


events, roots, _, _ = parse('work/control.ir')
data = json.loads(Path('work/prices.json').read_text())
scale = data['cost_scale']
assert scale > 0
reads = defaultdict(Counter)
starts = dict.fromkeys(range(32), 0)
cut = 0
for op, dest, operands in events.values():
    if op == 'copy':
        continue
    cut += 1
    for operand in operands:
        reads[roots[operand]][cut] += 1
    cut += 1
    if dest is not None:
        starts[roots[dest]] = cut

prices = np.zeros((cut, 7), dtype=np.int64)
for cut, tier, price in data['prices']:
    assert price >= 0 and 1 <= tier <= 7 and prices[cut, tier-1] == 0
    prices[cut, tier-1] = price

# A gap can copy directly or create a temporary tier-one relay. Arithmetic
# cannot add a replica of a previously existing semantic value.
masks = list(range(1, 128))
tier = lambda mask: (mask & -mask).bit_length()
inf = 10**12
assert prices.sum() + 100_000*scale < inf

def gap_cost(source, target):
    added = target & ~source
    n = added.bit_count()
    if not n:
        return 0
    low = tier(source)
    return scale*min(low+(n-1)*min(low, tier(added)), low+n)

gaps = np.array([[gap_cost(a, b) for b in masks] for a in masks], dtype=np.int64)
arith = np.array([[inf if b & ~a else 0 for b in masks] for a in masks], dtype=np.int64)
occupied = np.array([[(m >> i) & 1 for i in range(7)] for m in masks], dtype=np.int64)
rent = prices @ occupied.T
tiers = np.array([tier(m) for m in masks])
indices = {r: i for i, r in reversed(list(enumerate(roots)))}
budgets = {}
for r, start in starts.items():
    values = np.where(occupied.sum(axis=1) == 1, rent[start], inf)
    for cut in range(start+1, max(reads[r])+1):
        transition = gaps if cut % 2 else arith
        values = (values[:, None]+transition).min(axis=0)
        values += rent[cut] + scale*reads[r][cut]*tiers
    budgets[str(indices[r])] = int(values.min())

assert budgets == data['budgets']
floor = sum(budgets.values()) - int(prices.sum(axis=0) @ np.arange(1, 14, 2))
assert floor == 665*scale
print(f'{len(budgets)} root minima, {len(data["prices"])} prices, fixed-order floor {floor}/{scale}')
