"""Nested suffix cut windows with exact semantic demand and fixed physical read ports."""
from pathlib import Path
import sys

from trace_ports import build, rank_mod


def profile(path, tier):
    score, states, args, kinds, dsts, quad, ends, linear = build(path, with_linear=True)
    packed = {v: (quad[v] << 32) | linear[v] for v in quad}
    last = len(args) + 1
    events = [[j, a, v] for j, operands in args.items() for v, a in operands]
    events += [[last, dsts[v], v] for v in ends]
    last_high_read = {}
    for j, a, v in events:
        if a > tier:
            last_high_read[v] = j
    all_cuts = []
    for cut, state in enumerate(states):
        # Later multiplications are individual fresh seeds, including duplicates.
        seeds = [packed[v] for v in kinds if v > cut and kinds[v] == 'mul']
        demands = [packed[v] for v in ends]
        demands += [packed[v] for j, operands in args.items() if j > cut
                    for v, _ in operands if not quad[v]]
        live = {v for j, a, v in events if v <= cut < j and state[a] == v}
        assert rank_mod(seeds + [packed[v] for v in live], demands) == 0
        cheap = {v for a, v in state.items() if a <= tier}
        available = set(last_high_read) & live
        # Every high live port must eventually pay a distinct last read.
        assert all(cut < last_high_read[v] for v in available)
        demand = rank_mod(seeds, demands)
        exact = rank_mod(seeds + [packed[v] for v in cheap], demands)
        assert exact <= len(available)
        all_cuts.append((demand, exact, available))
    # Integer covering LP is integral: a version participates on one interval
    # from birth to the last read. Select cheapest one-use ports greedily by
    # farthest right endpoint. Cut constraints use either just capacity or the
    # span of actual cheap cells.
    def cover(exact):
        chosen = set()
        for cut, (demand, conditional, available) in enumerate(all_cuts):
            required = conditional if exact else max(0, demand - tier)
            missing = max(0, required - len(chosen & available))
            options = sorted(available - chosen, key=lambda v: (-last_high_read[v], v))
            assert len(options) >= missing
            chosen.update(options[:missing])
        return len(chosen)
    return score, max(d for d, _, _ in all_cuts), max(q for _, q, _ in all_cuts), cover(False), cover(True), len(last_high_read), sum(a > tier for _, a, _ in events)


if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        for tier in (4, 9, 16, 25):
            print(path.name, tier, *profile(path, tier))
