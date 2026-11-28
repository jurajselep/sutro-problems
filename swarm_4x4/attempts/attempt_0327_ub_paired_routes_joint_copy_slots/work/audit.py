"""Compare full emitted IR schedules against the ordered arithmetic DAG."""
from collections import Counter, defaultdict
from itertools import combinations
import sys

from replica_intervals import parse


def audit(path):
    replicas, arithmetic, copies, outputs, exit_tick = parse(path)
    root = lambda i: replicas[i].root
    signature = (tuple((op, tuple(map(root, src))) for _, op, _, src in arithmetic),
                 tuple(map(root, outputs)))
    cost = Counter()
    use = defaultdict(list)
    for t, op, _, sources in arithmetic:
        for i in sources:
            cost[op] += replicas[i].tier
            use[i].append(t)
    for _, _, i in copies:
        cost['copy'] += replicas[i].tier
    cost['exit'] = sum(replicas[i].tier for i in outputs)
    useful = defaultdict(list)
    for i in use:
        useful[root(i)].append(i)
    overlaps = {}
    for r, indices in useful.items():
        cuts = set()
        for i, j in combinations(indices, 2):
            birth = max(replicas[i].birth, replicas[j].birth)
            end = min(max(use[i]), max(use[j]))
            cuts.update(t // 16 - 1 for t, *_ in arithmetic if birth < t <= end)
        if cuts:
            overlaps[r] = sorted(cuts)
    paths = defaultdict(list)
    for t, i, p in copies:
        paths[root(i)].append((t // 16, replicas[p].tier, replicas[i].tier,
                               [t // 16 - 1 for t in use[i]]))
    for t in sorted({0, *(r.birth for r in replicas), exit_tick - 1}):
        live = [r for r in replicas if r.birth <= t < max(r.reads)]
        assert len({r.address for r in live}) == len(live)
        tier_counts = Counter(r.tier for r in live)
        assert all(n <= 2 * band - 1 for band, n in tier_counts.items())
    print(path, 'score', cost.total(), 'copies', len(copies), 'charges', dict(cost),
          'useful overlaps', dict(sorted(overlaps.items())))
    return signature, paths


if __name__ == '__main__':
    control, old = audit(sys.argv[1])
    for path in sys.argv[2:]:
        signature, new = audit(path)
        assert signature == control
        print('Ordered arithmetic, semantic operands and output order match.')
        for r in sorted(old.keys() | new.keys()):
            if old.get(r) != new.get(r):
                print('root', r, old.get(r), '->', new.get(r))
