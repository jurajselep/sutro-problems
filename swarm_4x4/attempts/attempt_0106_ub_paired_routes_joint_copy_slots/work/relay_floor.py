"""Integer price replay with mandatory two-hop ancestry for one input.

The previous all-mask certificate prices all unmodified families. This filter
substitutes a menu with explicit source/relay/final lifetimes and copy charges
for one family. Copy gaps can have arbitrary transient occupancy.
"""
from itertools import product
from pathlib import Path
import json
import sys

import numpy as np

from relay import ea, HERE, ATTEMPTS
from relay_sat import parse, STRIDE

PRIOR = next(ATTEMPTS.glob('attempt_0094*/work'))
sys.path.insert(0, str(PRIOR))
from dual_replay import replay


def priced_triple(a, b, c, rule, spill):
    if rule == 'any':
        return a.min(axis=1) + b.min(axis=1) + c.min(axis=1)
    best = np.full(len(a), 10**13, dtype=np.int64)
    for x, y, z in product(range(7), repeat=3):
        pairs = ((x, y), (x, z), (y, z))
        if rule == 'distinct':
            ok = all(u != v or (spill and u == 6) for u, v in pairs)
        else:
            assert rule == 'descending'
            ok = all(u > v or (spill and u == v == 6) for u, v in pairs)
        if ok:
            np.minimum(best, a[:, x] + b[:, y] + c[:, z], out=best)
    return best


def solve(path=HERE/'control.ir'):
    replay(str(path), str(PRIOR/'dual/prices.npz'), str(HERE/'relay_dual_allowed.json'))
    budgets = json.loads((HERE/'budgets.json').read_text())
    unit = budgets['cost_scale']
    _, _, roots, arith, _, _, _, _, _ = parse(path)
    read_cuts = [[] for _ in range(32)]
    for time, _, _, sources in arith:
        for src in sources:
            if roots[src] < 32:
                read_cuts[roots[src]].append(2*time//STRIDE - 1)
    prices = np.zeros((2*len(arith)+2, 7), dtype=np.int64)
    for cut, t, fee in budgets['prices']:
        prices[cut, t-1] = fee
    assert not prices[:, 6].any()
    pref = np.vstack([np.zeros(7, dtype=np.int64), np.cumsum(prices, axis=0)])
    tier_cost = np.arange(1, 8, dtype=np.int64)*unit
    keys = [
        ('all_three_distinct_separate', 'distinct', True, True, False),
        ('all_three_descending_separate', 'descending', True, True, False),
        ('two_or_three_descending_separate', 'descending', False, True, False),
        ('two_or_three_distinct_separate', 'distinct', False, True, False),
        ('all_three_distinct_any_gap', 'distinct', True, False, False),
        ('two_or_three_distinct_any_gap', 'distinct', False, False, False),
        ('all_three_distinct_separate_spill', 'distinct', True, True, True),
        ('two_or_three_distinct_separate_spill', 'distinct', False, True, True),
    ]
    opt = {k: [] for k, *_ in keys}
    zero_routes = []
    broad_routes = []
    descending_routes = []
    for root, reads in enumerate(read_cuts):
        rd = np.array(reads, dtype=np.int64)
        assert len(rd) == 4
        best = {k: 10**13 for k, *_ in keys}
        for parts in product(range(3), repeat=4):
            if 1 not in parts or parts[-1] != 2 or parts.count(2) < 2:
                continue
            part = np.array(parts)
            # Each copy lies between a post-arithmetic and the next pre-arithmetic cut.
            g0, g1 = np.meshgrid(np.arange(min(rd[part != 0])//2+1),
                                 np.arange(min(rd[part == 2])//2+1), indexing='ij')
            allowed = g0 <= g1
            s1, s2 = (2*g0[allowed]+1), (2*g1[allowed]+1)
            end0 = np.maximum(s1, max(rd[part == 0])+1) if 0 in parts else s1
            end1 = np.maximum(s2, max(rd[part == 1])+1)
            end2 = max(rd[part == 2])+1
            a = pref[end0] + (parts.count(0)+1)*tier_cost
            b = pref[end1] - pref[s1] + (parts.count(1)+1)*tier_cost
            c = pref[end2] - pref[s2] + parts.count(2)*tier_cost
            groups = {}
            for k, rule, require_original, separate, spill in keys:
                if require_original and 0 not in parts:
                    continue
                if (rule, spill) not in groups:
                    groups[rule, spill] = priced_triple(a, b, c, rule, spill)
                vals = groups[rule, spill]
                if k == 'all_three_distinct_separate':
                    valid = (s1 < s2) & (vals == budgets['budgets'][str(root)])
                    zero_routes.extend((root, int(x)//2, int(y)//2, parts)
                                       for x, y in zip(s1[valid], s2[valid]))
                if k == 'two_or_three_descending_separate':
                    valid = (s1 < s2) & (vals == budgets['budgets'][str(root)])
                    descending_routes.extend((root, int(x)//2, int(y)//2, parts)
                                             for x, y in zip(s1[valid], s2[valid]))
                if k == 'two_or_three_distinct_separate':
                    valid = (s1 < s2) & (vals == budgets['budgets'][str(root)])
                    broad_routes.extend((root, int(x)//2, int(y)//2, parts)
                                        for x, y in zip(s1[valid], s2[valid]))
                if separate:
                    vals = vals[s1 < s2]
                if len(vals):
                    best[k] = min(best[k], int(vals.min()))
        for k in best:
            numerator = 665*unit - budgets['budgets'][str(root)] + best[k]
            assert numerator >= 665*unit
            opt[k].append(numerator)
    print('unit', unit)
    for k, vals in opt.items():
        lo = min(vals)
        root_ids = [r for r, v in enumerate(vals) if v == lo]
        exact_665 = [r for r, v in enumerate(vals) if v == 665*unit]
        print(k, 'global', lo, '/', unit, 'minimum roots', root_ids,
              '665 admissible roots', exact_665)
        print('root numerators', vals)
    (HERE/'zero_routes.json').write_text(json.dumps(zero_routes))
    (HERE/'broad_routes.json').write_text(json.dumps(broad_routes))
    (HERE/'descending_routes.json').write_text(json.dumps(descending_routes))
    print('zero reduced cost separated all-node routes:', len(zero_routes),
          'with original optional:', len(broad_routes), flush=True)


if __name__ == '__main__':
    solve()
