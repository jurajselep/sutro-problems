"""Replay the incumbent capacity price as a fixed-DAG lower bound, with integer costs."""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from replica_flow import HISTORY, Trace, tier

INF = 10**12


def replay(control, certificate, output):
    trace = Trace(control)
    price_file = np.load(certificate)
    original_scale = int(price_file['scale'])
    prices = price_file['prices'].reshape(2 * len(trace.arithmetic) + 2, 7)
    unit = int(np.gcd.reduce(np.append(prices.ravel(), original_scale)))
    scale = original_scale // unit
    prices = prices // unit
    assert prices.min() >= 0 and prices[:, -1].max() == 0
    assert prices.sum() + 100000 * scale < INF // 2

    masks = np.arange(1, 128)
    cheapest = np.array([tier(int(m & -m)) for m in masks])
    occupancy = (masks[:, None] & (1 << np.arange(7))) != 0
    starts = dict.fromkeys(range(32), 0)
    starts.update({op.dst: 2*i + 2 for i, op in enumerate(trace.arithmetic)})
    reads = {r: Counter() for r in starts}
    for i, sources in enumerate([op.src for op in trace.arithmetic] + [trace.outputs]):
        for src in sources:
            reads[trace.root[src]][2*i + 1] += 1

    # A free gap may add any missing tiers. Either create the cheapest new
    # target first or use at least one extra, temporary tier as a relay.
    gap = np.zeros((127, 127), dtype=np.int64)
    drop = np.zeros_like(gap)
    gap_copy_cap = np.zeros_like(gap)
    for row, before in enumerate(masks.tolist()):
        for col, after in enumerate(masks.tolist()):
            missing = after & ~before
            if missing:
                count = missing.bit_count()
                a = tier(before & -before)
                b = tier(missing & -missing)
                direct = a + (count-1)*min(a, b)
                relay = a + count
                gap[row, col] = scale * min(direct, relay)
                gap_copy_cap[row, col] = count + int(relay <= direct)
                drop[row, col] = INF
    after_cut = {0: drop, 1: gap}
    area = prices @ occupancy.T
    budgets = {}
    allowed = {}
    gap_caps = [0] * len(trace.gaps)
    for r, start in starts.items():
        end = max(reads[r])
        node_price = {t: area[t] + scale * reads[r][t] * cheapest
                      for t in range(start, end + 1)}
        costs = {start: np.where(occupancy.sum(axis=1) == 1, node_price[start], INF)}
        for t in range(start + 1, end + 1):
            transition = after_cut[t % 2]
            costs[t] = node_price[t] + np.min(costs[t-1][:, None] + transition, axis=0)
        budget = int(costs[end].min())
        budgets[r] = budget
        suffix = np.zeros(len(masks), dtype=np.int64)
        for t in range(end, start - 1, -1):
            allowed[f'{r},{t}'] = masks[costs[t] + suffix == budget].tolist()
            transition = after_cut[t % 2]
            remaining = transition + (node_price[t] + suffix)[None, :]
            if t % 2 and t > start:
                tight = costs[t-1][:, None] + remaining == budget
                gap_caps[(t-1)//2] += int(gap_copy_cap[tight].max())
            suffix = remaining.min(axis=1)

    cap_cost = int((prices * np.arange(1, 14, 2)).sum())
    value = sum(budgets.values()) - cap_cost
    print(f'Integer fixed-DAG floor {value}/{scale}, replayed for {len(budgets)} semantic values.')
    assert value == 665 * scale
    print('Copy slot caps from tight gaps:', dict(sorted(Counter(gap_caps).items())))
    payload = {
        'cost_scale': scale,
        'prices': [[int(i), int(t)+1, int(prices[i, t])] for i, t in np.argwhere(prices > 0)],
        'budgets': budgets,
        'allowed': allowed,
        'gap_caps': gap_caps,
    }
    Path(output).write_text(json.dumps(payload) + '\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--control', default='work/control.ir')
    p.add_argument('--certificate', default=HISTORY/'prices.npz')
    p.add_argument('--output', default='work/dual.json')
    a = p.parse_args()
    replay(a.control, a.certificate, a.output)
