"""Check the integer capacity-price budgets on this ordered arithmetic DAG."""
from collections import Counter, defaultdict
import json
from pathlib import Path

import numpy as np

from pinned_fork import parse

base, arithmetic, _, outputs, _ = parse('work/control.ir')
price_data = json.loads(Path('work/prices.json').read_text())
scale = price_data['cost_scale']
assert scale > 0
tiers = 7
prices = np.zeros((2 * len(arithmetic) + 2, tiers), dtype=np.int64)
priced_cuts = set()
for cut, tier, price in price_data['prices']:
    assert price >= 0 and 1 <= tier <= tiers and (cut, tier) not in priced_cuts
    priced_cuts.add((cut, tier))
    prices[cut, tier - 1] = price

starts = {i: 0 for i in range(32)}
starts.update({i: 2 * j + 2 for j, (_, _, i, _) in enumerate(arithmetic)})
serial = {base[i].root: i for i in starts}
reads = defaultdict(Counter)
for j, operands in enumerate([src for _, _, _, src in arithmetic] + [outputs]):
    for operand in operands:
        reads[serial[base[operand].root]][2 * j + 1] += 1

masks = np.arange(1, 1 << tiers)
first_tier = np.array([(mask & -mask).bit_length() for mask in masks.tolist()])
popcount = np.array([i.bit_count() for i in range(1 << tiers)])
lowest = np.insert(first_tier, 0, 0)
added = masks[None, :] & ~masks[:, None]
new_tier_count = popcount[added]
cheapest_source = first_tier[:, None]
direct = cheapest_source + (new_tier_count - 1) * np.minimum(cheapest_source, lowest[added])
through_tier_one = cheapest_source + new_tier_count
gap = scale * np.where(added, np.minimum(direct, through_tier_one), 0)
unreachable = 10**12
assert prices.sum() + 100_000 * scale < unreachable
arithmetic_edge = np.where(added, unreachable, 0)
occupied = (masks[:, None] & (1 << np.arange(tiers))) != 0
rents = prices @ occupied.T
budgets = {}
for i, first_cut in starts.items():
    value = np.where(popcount[masks] == 1, rents[first_cut], unreachable)
    for cut in range(first_cut + 1, max(reads[i]) + 1):
        edge = gap if cut % 2 else arithmetic_edge
        charge = scale * reads[i][cut] * first_tier
        value = (value[:, None] + edge).min(axis=0) + charge + rents[cut]
    budgets[str(i)] = int(value.min())

assert budgets == price_data['budgets']
bound = sum(budgets.values()) - int(prices.sum(axis=0) @ np.arange(1, 2 * tiers, 2))
assert bound == 665 * scale
print(f'Checked {len(budgets)} root budgets and {len(priced_cuts)} priced cuts: {bound}/{scale}')
