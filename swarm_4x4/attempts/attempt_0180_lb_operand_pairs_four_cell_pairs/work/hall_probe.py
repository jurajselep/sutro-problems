"""Match one full-origin and one four-cell supply demand per required direction."""
from collections import Counter
from pathlib import Path
import sys


def matching(edges):
    owners = {}

    def augment(demand, visited):
        for port in edges[demand]:
            if port in visited:
                continue
            visited.add(port)
            if port not in owners or augment(owners[port], visited):
                owners[port] = demand
                return True
        return False

    free = [demand for demand in edges if not augment(demand, set())]
    reached = set(free)
    neighbors = set()
    stack = free.copy()
    while stack:
        for port in edges[stack.pop()]:
            if port not in neighbors:
                neighbors.add(port)
                if port in owners and owners[port] not in reached:
                    reached.add(owners[port])
                    stack.append(owners[port])
    assert len(free) == len(reached) - len(neighbors)
    return len(free), Counter(kind for kind, _ in reached)


def supply(n0, n1, m4, cancels):
    initial_full = [('initial_full', i) for i in range(32)]
    initial_cheap = [('initial_cheap', i) for i in range(4)]
    high_mul = [('high_mul', i) for i in range(m4)]
    pure = [('pure', i) for i in range(n0)]
    cancel = [(kind, i) for i in range(cancels) for kind in ('cancel_full', 'cancel_cheap')]
    return initial_full + pure + cancel[::2], initial_cheap + high_mul + pure[:n1] + cancel[1::2]


def read_rows(path, visibility):
    for row in Path(path).read_text().splitlines():
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, row.split())
        incidence = max(120 + (5*c+3)//4, 121 if p < 40 else 120)
        if (visibility and p <= 38) or 4*p < 152+3*c+(c+3)//4:
            incidence = max(incidence, 122+c+c//4)
        yield n0, n1, m4, d, incidence - 2*p


def main(path, visibility=False):
    counts = Counter()
    for index, (n0, n1, m4, d, directions) in enumerate(read_rows(path, visibility), 1):
        full, cheap = supply(n0, n1, m4, d)
        edges = {(kind, i): ports for kind, ports in (('full', full), ('cheap', cheap))
                 for i in range(directions)}
        deficit, cut = matching(edges)
        # Cross-check all nonempty classes of possible Hall cuts.
        assert deficit == max(0, directions-len(full), directions-len(cheap),
                              2*directions-len(set(full + cheap)))
        counts[deficit] += 1
        print(index, directions, deficit, dict(cut))
    print('deficit histogram', dict(sorted(counts.items())))


if __name__ == '__main__':
    main(sys.argv[1], '--visibility' in sys.argv[2:])
