"""Aggregate address-one Hall relaxation of the cap-443 operand ledger."""
from collections import Counter
from pathlib import Path


def match(edges):
    """Return matching size and the alternating reachable Hall witness."""
    owner = {}
    def augment(u, seen):
        for v in edges[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = u
                return True
        return False

    free = [u for u in edges if not augment(u, set())]
    left = set(free)
    right = set()
    queue = list(free)
    for u in queue:
        for v in edges[u]:
            if v not in right:
                right.add(v)
                if v in owner and owner[v] not in left:
                    left.add(owner[v])
                    queue.append(owner[v])
    assert len(left) - len(right) == len(free)
    return len(free), Counter(x[0] for x in left)


def graph(n0, n1, m4, cancel, distinct, clean, restricted):
    # Four initial cells get one free two-token event each. Label both
    # tokens by role; at least one of the two is above address one
    # for any actual nontrivial binary supplier.
    roots = [(kind, i, port)
             for kind, count in [('initial', 4), ('mul', m4), ('cancel', cancel)]
             for i in range(count) for port in range(2)]
    pure = [('pure', i, port) for i in range(n0) for port in range(2)]
    expensive = [token for token in pure if token[1] < n1]
    all_slots = roots + pure
    touch_slots = [token for token in pure if token[2] == 0]
    return ({('primary', i): roots + expensive if restricted else all_slots
             for i in range(distinct)}
            | {('secondary', i): all_slots for i in range(distinct)}
            | {('touch', i): touch_slots for i in range(32-clean)})


def main():
    counts = Counter()
    for i, line in enumerate(Path(__file__).with_name('rows443.txt').read_text().splitlines(), 1):
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, line.split())
        # Clean and frequent covers both need the distinct direction count.
        results = []
        for restricted in [False, True]:
            vals = []
            for clean in range(33):
                freq = max(c, clean)
                distinct = 120 + (5*freq + 3)//4 - 2*p
                vals.append((*match(graph(n0, n1, m4, d, distinct, clean, restricted)), clean))
                if vals[-1][0] == 0:
                    break
            results.append(min(vals, key=lambda item: item[0]))
        counts[tuple(x[0] for x in results)] += 1
        print(i, p, results)
    print('Deficit histogram (untyped, typed):', dict(counts))


if __name__ == '__main__':
    main()
