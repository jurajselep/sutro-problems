"""Verify exact emitted lifetimes, operand identity, and read cost."""
from collections import Counter, defaultdict
from itertools import combinations
import sys

from tier_flow import parse, signature


def audit(path):
    events, roots, tiers, _ = parse(path)
    birth = dict.fromkeys(range(32), 0)
    last = {}
    cost = Counter()
    arithmetic_reads = defaultdict(list)
    copies = []
    for tick, (op, dest, operands) in events.items():
        if dest is not None:
            birth[dest] = tick
        if op == 'copy':
            copies.append((tick, dest, operands[0]))
        for i in operands:
            cost[op] += tiers[i]
            last[i] = tick
            if op not in ('copy', 'exit'):
                arithmetic_reads[i].append(tick)
    for tick in [0, *events]:
        residents = Counter(tiers[i] for i in birth if birth[i] <= tick < last[i])
        assert all(count <= 2*tier-1 for tier, count in residents.items())
    groups = defaultdict(list)
    for i in arithmetic_reads:
        groups[roots[i]].append(i)
    overlaps = {}
    for r, ids in groups.items():
        cuts = {tick//16-1 for i, j in combinations(ids, 2)
                for tick in events
                if tick % 16 == 0 and max(birth[i], birth[j]) < tick
                <= min(max(arithmetic_reads[i]), max(arithmetic_reads[j]))}
        if cuts:
            overlaps[r] = sorted(cuts)
    print(path, 'score', cost.total(), 'copies', len(copies), 'charges', dict(cost))
    print('useful overlaps', overlaps)
    for tick, i, src in copies:
        if roots[i] not in overlaps:
            continue
        print('root', roots[i], 'birth', tick//16, tick%16, 'tier', tiers[src], '->', tiers[i],
              'last read tick', last[i], 'arithmetic reads',
              [t//16-1 for t in arithmetic_reads[i]])
    return signature(events, roots)


if __name__ == '__main__':
    frozen = audit(sys.argv[1])
    for path in sys.argv[2:]:
        assert frozen == audit(path)
    print('Ordered arithmetic operations, operands and outputs are identical.')
