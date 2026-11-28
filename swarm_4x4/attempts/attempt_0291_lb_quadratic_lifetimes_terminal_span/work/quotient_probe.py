"""Replay exact integer semantics and compare simultaneous cut ranks over GF(2)."""
from pathlib import Path
import sys

sys.path.insert(0, str(next(Path('..').glob('attempt_0277*/work')).resolve()))
from prime_cut import combine, multiply, score_4x4

LINEAR = 32
TARGETS = [
    {(4*i+k, 16+4*k+j): 1 for k in range(4)}
    for i in range(4) for j in range(4)
]

def packed(poly, squares):
    return sum(1 << (m[0] if len(m) == 1 else LINEAR + m[0]*LINEAR + m[1])
               for m, c in poly.items() if c % 2 and
               (len(m) == 1 or squares or m[0] != m[1]))

def extend(basis, vectors):
    for v in vectors:
        while v:
            p = v.bit_length()
            if p not in basis:
                basis[p] = v
                break
            v ^= basis[p]

def joint_floors(path, squares):
    source = path.read_text()
    lines = source.strip().splitlines()
    memory = {int(a): {(i,): 1} for i, a in enumerate(lines[0].split(','))}
    outputs = [int(a) for a in lines[-1].split(',')]
    snapshots, products, ports, reads = [memory.copy()], [], [], []
    for line in lines[1:-1]:
        op, args = line.split()
        d, *src = map(int, args.split(','))
        polynomials = [memory[a] for a in src]
        if op == 'mul':
            memory[d] = multiply(*polynomials)
        elif op == 'copy':
            memory[d] = polynomials[0]
        else:
            memory[d] = combine(*polynomials, 1 if op == 'add' else -1)
        products.append(packed(memory[d], squares) if op == 'mul' else 0)
        projected = [packed(p, squares) for p in polynomials]
        ports.append([v for v in projected if v.bit_length() <= LINEAR])
        reads.append(src)
        snapshots.append(memory.copy())
    assert [memory[a] for a in outputs] == TARGETS
    targets = [packed(p, squares) for p in TARGETS]
    tiers = (1, 4, 9, 16, 25, 36)
    seen = {a: sum(x > a for rr in reads for x in rr) + sum(x > a for x in outputs)
            for a in tiers}
    actual = seen.copy()
    seen = {a: n - sum(x > a for x in outputs) for a, n in actual.items()}
    suffix, pure, floors, critical = {}, {}, {}, None
    for cut in range(len(snapshots)-1, -1, -1):
        if cut < len(reads):
            extend(suffix, [products[cut]])
            extend(pure, ports[cut])
            for tier in tiers:
                seen[tier] -= sum(x > tier for x in reads[cut])
        demand_vectors = list(pure.values()) + targets
        demand_basis = suffix.copy()
        extend(demand_basis, demand_vectors)
        result = [len(pure), len(demand_basis)-len(suffix)]
        for tier in tiers:
            cheap = suffix.copy()
            extend(cheap, (packed(p, squares) for a, p in snapshots[cut].items() if a <= tier))
            ref = len(cheap)
            extend(cheap, demand_vectors)
            result.append(seen[tier] + len(cheap)-ref)
        assert all(x <= actual[t] for t, x in zip(tiers, result[2:]))
        floors[cut] = result
        if critical is None and len(pure) == LINEAR:
            critical = cut
    return floors, critical, actual, score_4x4(source)

def report(path):
    alt, critical, actual, score = joint_floors(path, False)
    exact, exact_critical, _, _ = joint_floors(path, True)
    strict = [c for c in alt if exact[c][1] > alt[c][1]]
    maxima = [max(r[i] for r in alt.values()) for i in range(1,8)]
    exact_maxima = [max(r[i] for r in exact.values()) for i in range(1,8)]
    print(path.name, score, 'critical', critical, exact_critical,
          'widths', alt[critical][1], exact[exact_critical][1],
          'critical R25 floors', alt[critical][6], exact[exact_critical][6],
          'critical R16 floors', alt[critical][5], exact[exact_critical][5],
          'strict widths', len(strict), 'first', min(strict, default=None),
          'alternating maxima', maxima, 'full-square maxima', exact_maxima,
          'reads', list(actual.values()))
    return len(strict)

if __name__ == '__main__':
    paths = [Path(p) for p in sys.argv[1:]]
    print('strict width cuts total', sum(map(report, paths)))
