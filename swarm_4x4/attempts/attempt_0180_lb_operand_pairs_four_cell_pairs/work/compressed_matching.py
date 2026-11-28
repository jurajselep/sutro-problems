"""Replay the Lean-justified port compression on the frozen frontier."""
import sys
from collections import Counter
from pathlib import Path

from hall_probe import matching, read_rows


def probe(row, need, compressed):
    c, n0, n1, n4, m4, _, _, _, _, _, r9, _, _, d = row
    charge4 = 3 if compressed and n4 < 28 else 0
    cap4 = 4 + m4 + n1 + d - charge4
    # At nine cells at least eight reads/exits are quadratic. Enumerate
    # every count allocation consistent with both tier budgets.
    best9 = None
    for n9 in range(max(0, 23-c), min(n4, r9-8) + 1):
        m9 = min(m4, r9-8-n9)
        charge9 = 3 if compressed and n9 < 23 else 0
        cap9 = 9 + m9 + n1 + d - charge9
        best9 = cap9 if best9 is None else max(best9, cap9)
    assert best9 is not None
    supplies = {4: max(0, cap4), 9: max(0, best9)}
    ports = {tier: [(tier, j) for j in range(count)] for tier, count in supplies.items()}
    edges = {(tier, j): ports[tier] for tier in supplies for j in range(need)}
    deficit, cut = matching(edges)
    assert deficit == sum(max(0, need - count) for count in supplies.values())
    return deficit, cut, supplies


def main(path, visibility):
    counts = Counter()
    for i, (line, (_, _, _, _, need)) in enumerate(zip(
            Path(path).read_text().splitlines(), read_rows(path, visibility), strict=True), 1):
        row = list(map(int, line.split()))
        baseline = probe(row, need, False)
        assert baseline[0] == 0
        deficit, cut, ports = probe(row, need, True)
        counts[deficit] += 1
        print(i, f'D={need}', f'ports={ports}', f'deficit={deficit}', f'cut={dict(cut)}')
    print('deficit histogram', dict(sorted(counts.items())))


if __name__ == '__main__':
    main(sys.argv[1], '--visibility' in sys.argv[2:])
