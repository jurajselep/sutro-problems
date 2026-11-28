"""Recheck the historical capacity-price certificate on this attempt's actual DAG."""
from pathlib import Path
import numpy as np
from fork_sat import STRIDE, parse


def replay(path='work/control.ir', certificate='work/dual/prices.npz', save=None):
    _, born, root, arithmetic, _, exit_time, outputs, _, _ = parse(path)
    n_cuts = 2 * len(arithmetic) + 2
    data = np.load(certificate)
    scale = int(data['scale'])
    prices = data['prices'].reshape(n_cuts, 7)
    assert np.issubdtype(prices.dtype, np.integer)
    assert scale > 0 and prices.min() >= 0
    assert int(prices.max()) * prices.size + 100000 * scale < 10**14
    capacities = np.tile([1, 3, 5, 7, 9, 11, len(arithmetic) + 32], (n_cuts, 1))
    masks = range(1, 128)
    cheapest = np.array([(m & -m).bit_length() for m in masks])
    occupancy = np.array([[(m >> i) & 1 for i in range(7)] for m in masks])
    area = prices @ occupancy.T
    inf = 10**14
    gap = np.zeros((127,127), dtype=np.int64)
    gap_copies = np.zeros_like(gap)
    subset = np.zeros_like(gap)
    for i, a in enumerate(masks):
        for j, b in enumerate(masks):
            additions = b & ~a
            n = additions.bit_count()
            if n:
                cheap_a = cheapest[i]
                cheap_b = (additions & -additions).bit_length()
                direct = cheap_a + (n - 1) * min(cheap_a, cheap_b)
                temporary = cheap_a + n
                gap[i, j] = scale * min(direct, temporary)
                gap_copies[i, j] = n + int(temporary < direct)
                subset[i, j] = inf
    starts = {v: 0 for v in range(32)}
    starts.update({v: 2*t//STRIDE for t, _, v, _ in arithmetic})
    reads = {v: np.zeros(n_cuts, dtype=np.int64) for v in starts}
    for t, _, _, src in arithmetic + [(exit_time, 'exit', None, outputs)]:
        for v in src:
            reads[root[v]][2*t//STRIDE - 1] += 1
    total = 0
    allowed = {}
    budgets = {}
    minimum_copies = {}
    # Base exceeds any possible sum of transition copy counts in this relaxation.
    base = 8*n_cuts + 1
    for v, begin in starts.items():
        end = int(np.flatnonzero(reads[v])[-1])
        point_cost = area + scale * reads[v][:, None] * cheapest[None, :]
        cost = point_cost[begin].copy()
        cost[occupancy.sum(axis=1) != 1] = inf
        forward = {begin: cost}
        lex = np.where(cost == inf, inf, cost * base)
        for k in range(begin + 1, end + 1):
            transition = gap if k % 2 else subset
            cost = (cost[:, None] + transition).min(axis=0) + point_cost[k]
            forward[k] = cost
            if k % 2:
                lex = (lex[:, None] + gap * base + gap_copies).min(axis=0)
            else:
                lex = (lex[:, None] + subset).min(axis=0)
            lex += point_cost[k] * base
        minimum = int(cost.min())
        budgets[v] = minimum
        lex_cost, copy_count = divmod(int(lex.min()), base)
        assert lex_cost == minimum
        minimum_copies[v] = copy_count
        total += minimum
        backward = np.zeros(127, dtype=np.int64)
        allowed[v, end] = (np.flatnonzero(cost == minimum) + 1).tolist()
        for k in range(end - 1, begin - 1, -1):
            transition = gap if (k + 1) % 2 else subset
            backward = (transition + (backward + point_cost[k + 1])[None, :]).min(axis=1)
            allowed[v, k] = (np.flatnonzero(forward[k] + backward == minimum) + 1).tolist()
    numerator = total - int((prices * capacities).sum())
    print(f'Fixed-DAG exact capacity-price replay: {numerator}/{scale}')
    assert numerator == 665*scale
    print(f"Copies required by priced paths at cost 665: {sum(minimum_copies.values())}")
    if save:
        import json
        Path(save).write_text(json.dumps({f'{v},{k}': val for (v,k), val in allowed.items()}))
        unit = int(np.gcd.reduce(np.append(prices.ravel(), scale)))
        assert all(value % unit == 0 for value in budgets.values())
        Path(save).with_name('budgets.json').write_text(json.dumps({
            'cost_scale': scale // unit,
            'prices': [[cut, i + 1, int(value) // unit]
                       for cut, row in enumerate(prices) for i, value in enumerate(row)
                       if value],
            'budgets': {v: value // unit for v, value in budgets.items()},
            'copy_floors': minimum_copies,
        }))


if __name__ == '__main__':
    replay(save='work/dual/allowed.json')
