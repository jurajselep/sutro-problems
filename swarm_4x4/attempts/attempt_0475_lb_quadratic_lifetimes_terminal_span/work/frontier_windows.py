"""Charge high reads between two cuts, allowing future products and high end carries."""
import argparse
import json
from pathlib import Path

from deadline_quotient import LINEAR, add, product, replay


def prefix_contributions(states, ops, outputs, tier):
    """Replay exact output coefficients backward and retain only cheap end ports."""
    tags = {a: 1 << i for i, a in enumerate(outputs)}
    demand = [None] * len(states)
    for t in range(len(ops), -1, -1):
        rows = [0] * len(outputs)
        for a, mask in tags.items():
            if a <= tier:
                q = states[t][a] >> 32
                while mask:
                    bit = mask & -mask
                    mask ^= bit
                    rows[bit.bit_length() - 1] ^= q
        demand[t] = rows
        if t:
            op, dst, src = ops[t - 1]
            flow = tags.pop(dst, 0)
            if op != "mul" and flow:
                for a in src:
                    tags[a] = tags.get(a, 0) ^ flow
    return demand


def measure(states, ops, deadlines, tier, credit_all=False, tagged=False, recombine=False):
    n = len(ops)
    target = [q for _, q in deadlines.values()]
    outputs = [addr for addr, _ in deadlines.values()]
    tagged_targets = prefix_contributions(states, ops, outputs, tier) if tagged else None
    live = set(outputs)
    end_free = [None] * (n + 1)
    suffix = {}
    directions = {}
    observed = [0]
    best = [0] * (n + 1)
    predecessor = [None] * (n + 1)
    for ix, (_, _, src) in enumerate(ops):
        observed.append(observed[-1] +
                        sum(a > tier and states[ix][a] > LINEAR for a in src))
    for end in range(n, -1, -1):
        base = suffix.copy()
        for a in live:
            if a > tier:
                add(base, states[end][a] >> 32)
        end_free[end] = base
        if end:
            op, dst, src = ops[end - 1]
            live.discard(dst)
            live.update(src)
            if op == 'mul':
                if recombine:
                    for a in src:
                        value = states[end - 1][a]
                        if value > LINEAR or not value:
                            continue
                        prior = list(directions.values())
                        size = len(prior)
                        add(directions, value)
                        if len(directions) > size:
                            for other in prior + [value]:
                                add(suffix, product(value, other) >> 32)
                else:
                    add(suffix, states[end][dst] >> 32)
    strongest = (0, 0, 0)
    for start in range(n):
        if best[start] > best[start + 1]:
            best[start + 1] = best[start]
            predecessor[start + 1] = (start, 0)
        low = {}
        for a, val in states[start].items():
            if a <= tier:
                add(low, val >> 32)
        for end in range(start + 1, n + 1):
            op, dst, _ = ops[end - 1]
            if op == 'mul' and (credit_all or dst <= tier):
                add(low, states[end][dst] >> 32)
            base = {} if tagged else end_free[end].copy()
            for q in low.values():
                add(base, q)
            size = len(base)
            for q in (tagged_targets[end] if tagged else target):
                add(base, q)
            floor = len(base) - size
            assert floor <= observed[end] - observed[start], (start, end, tier, floor)
            if floor > strongest[0]:
                strongest = (floor, start, end)
            if best[start] + floor > best[end]:
                best[end] = best[start] + floor
                predecessor[end] = (start, floor)
    windows = []
    at = n
    while predecessor[at] is not None:
        start, floor = predecessor[at]
        if floor:
            windows.append((start, at, floor))
        at = start
    return dict(single=strongest, disjoint=best[n], observed=observed[-1],
                windows=windows[::-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--recombine', action='store_true')
    parser.add_argument('--tagged', action='store_true')
    parser.add_argument('--credit-all', action='store_true')
    parser.add_argument('--tier', type=int, action='append')
    parser.add_argument('files', type=Path, nargs='+')
    args = parser.parse_args()
    for path in args.files:
        score, states, ops, deadlines = replay(path)
        data = {tier: measure(states, ops, deadlines, tier, args.credit_all, args.tagged, args.recombine)
                for tier in (args.tier or (4, 9, 16, 25))}
        print(json.dumps(dict(path=str(path), score=score, tiers=data)), flush=True)


if __name__ == '__main__':
    main()
