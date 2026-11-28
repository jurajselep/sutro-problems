"""Read floors from mandatory-root connectivity at permanent-write cuts."""
import argparse
from collections import Counter
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob('attempt_0207_*/work'))))
from window_probe import build, form_rank, reduction, window
from joint_probe import frontier


def component_floor(roots, targets):
    # Roots and targets are tagged by physical version. A target is not
    # identified with a root merely because their projected forms agree.
    sets = []
    deadlines = {}
    for stop, target in targets:
        eligible = {i: q for i, (birth, q) in enumerate(roots) if birth < stop}
        assert reduction(eligible.values())(target) == 0
        mandatory = {i for i in eligible
                     if reduction(q for j, q in eligible.items() if j != i)(target)}
        for i in mandatory:
            deadlines.setdefault(i, stop)
        absent_as_root = target not in eligible.values()
        merged = {i for i, (group, _) in enumerate(sets) if group & mandatory}
        count = int(absent_as_root) + sum(sets[i][1] for i in merged)
        for i in merged:
            mandatory |= sets[i][0]
        sets = [item for i, item in enumerate(sets) if i not in merged]
        sets.append((mandatory, count))
    # Actual components can merge these groups. The sum is still a lower
    # bound, since m-1 is superadditive for disjoint nonempty root sets.
    return max(sum(max(0, len(group) - 1) for group, _ in sets),
               sum(new_outputs for _, new_outputs in sets)), deadlines


def analyze(path):
    cost, states, args, kinds, dsts, quad, ends = build(path)
    cuts = [0, *sorted(ends)]
    results = {}
    for j, start in enumerate(cuts[:-1]):
        stop = cuts[-1]
        boundary, fresh, groups, actual = window(states, args, kinds, dsts, quad, ends, start, stop)
        targets = sorted((t, quad[t]) for g in groups.values() for t, _ in g)
        roots = [(0, q) for _, q in boundary] + [(t, q) for t, (_, q) in fresh.items()]
        merges, deadlines = component_floor(roots, targets)
        floor = 2 * merges
        ranks = Counter({r: len(g) for r, g in groups.items()})
        for tier in (4, 16, 25):
            baseline = frontier(boundary, fresh, groups, quad, stop, tier, 'split', actual)
            terminal = [(a, t) for t, _ in targets for v, a in args[t]
                        if quad[v] and v > start and kinds[v] != 'mul']
            lower = [(c + sum(a <= tier for a, _ in terminal),
                      e + sum(a > tier for a, _ in terminal)) for c, e in baseline]
            old = min(c + e for c, e in lower)
            actual_pair = (sum(n for a, n in actual.items() if a <= tier),
                           sum(n for a, n in actual.items() if a > tier))
            # A same-address pair has zero form in F2, hence cannot be a merge.
            assert max(old, floor) <= sum(actual_pair), (path, j, tier)
            results[j, tier] = old, max(old, floor), lower, actual_pair
        if j in (0, 7, 11, 15):
            print(path.name, cost, 'cut', j, 'ranks', dict(sorted(ranks.items())),
                  'old/new/front/actual at 4', results[j, 4], flush=True)
    print('strict cuts/tiers', sum(new > old for old, new, _, _ in results.values()),
          'max gain', max(new - old for old, new, _, _ in results.values()), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+', type=Path)
    for path in parser.parse_args().paths:
        analyze(path)
