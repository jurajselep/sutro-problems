"""Compare free suffix products, coupled suffix contributions and fixed residuals."""
import argparse
from pathlib import Path
from matmul import score_4x4

TIERS = (1, 4, 9, 16, 25, 36)
LINEAR = (1 << 32) - 1


def extend(basis, vectors):
    for value in vectors:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]


def product(a, b, *, squares):
    # Products with a zero operand remain zero even when the other operand has degree two.
    if not a or not b:
        return 0
    assert not (a | b) & ~LINEAR
    result = 0
    while a:
        x = (a & -a).bit_length() - 1
        a &= a - 1
        other = b
        while other:
            y = (other & -other).bit_length() - 1
            other &= other - 1
            if squares or x != y:
                result ^= 1 << (32 + 32 * min(x, y) + max(x, y))
    return result



def barrier_floors(ops, cut, memory, outputs, values, live, threshold):
    """Stop the free contribution at each paid read, using actual cheap products."""
    free = {}
    product_tags = {}
    demands = []
    coupled = []
    used = 0
    paid_basis = {}

    def observe(address, version):
        nonlocal used
        shadow = free.get(version, 0) if address <= threshold else 0
        used |= product_tags.get(version, 0) if address <= threshold else 0
        demands.append(values[version])
        coupled.append(shadow)

    for op, dst, src, addrs, dst_addr in ops[cut:]:
        for a, v in zip(addrs, src):
            if a > threshold:
                extend(paid_basis, [values[v]])
            if values[v] & ~LINEAR == 0:
                observe(a, v)
        if dst_addr > threshold:
            continue
        if op == 'mul':
            free[dst] = values[dst]
            product_tags[dst] = 1 << dst
        else:
            polynomial, tags = 0, 0
            for a, v in zip(addrs, src):
                if a <= threshold:
                    polynomial ^= free.get(v, 0)
                    tags ^= product_tags.get(v, 0)
            free[dst] = polynomial
            product_tags[dst] = tags
    for a in outputs:
        if a > threshold:
            extend(paid_basis, [values[memory[a]]])
        observe(a, memory[a])

    cheap = {}
    extend(cheap, (values[v] for a, v in live.items() if a <= threshold))
    reachable = cheap.copy()
    extend(reachable, (values[v] for v in range(len(values)) if used & (1 << v)))
    bundles = cheap.copy()
    extend(bundles, coupled)
    fixed = [d ^ s for d, s in zip(demands, coupled)]
    extend(paid_basis, cheap.values())
    paid_rank = len(paid_basis)
    extend(paid_basis, fixed)
    assert len(paid_basis) == paid_rank
    floors = []
    for basis, vectors in ((reachable, demands), (bundles, demands), (cheap, fixed)):
        rank = len(basis)
        extend(basis, vectors)
        floors.append(len(basis) - rank)
    return floors

def replay(path, *, squares):
    source = path.read_text()
    score = score_4x4(source)
    lines = source.strip().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    outputs = list(map(int, lines[-1].split(',')))
    memory = {addr: v for v, addr in enumerate(inputs)}
    values = [1 << v for v in range(32)]
    states = [memory.copy()]
    ops = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        versions = tuple(memory[a] for a in src)
        operands = [values[v] for v in versions]
        value = product(*operands, squares=squares) if op == 'mul' else operands[0]
        if op in ('sub', 'add'):
            value ^= operands[1]
        version = len(values)
        memory[dst] = version
        values.append(value)
        ops.append((op, version, versions, src, dst))
        states.append(memory.copy())
    target = [values[memory[a]] for a in outputs]
    transfers = [0] * len(values)
    for bit, a in enumerate(outputs):
        transfers[memory[a]] ^= 1 << bit

    all_products = {}
    low_products = [{} for _ in TIERS]
    strict_paid = [[] for _ in TIERS]
    critical_paid = None
    critical_linear = None
    barrier_strict = [[], []]
    earliest_at_budget = [None, None]
    suffix = [0] * 16
    pure = {}
    actual = [sum(a > t for _, _, _, src, _ in ops for a in src) +
              sum(a > t for a in outputs) for t in TIERS]
    earlier = actual.copy()
    for i, t in enumerate(TIERS):
        earlier[i] -= sum(a > t for a in outputs)
    records = []
    for cut in range(len(ops), -1, -1):
        if cut < len(ops):
            op, v, src, addrs, dst = ops[cut]
            if op == 'mul':
                extend(all_products, [values[v]])
                for tier, basis in zip(TIERS, low_products):
                    if dst <= tier:
                        extend(basis, [values[v]])
                for bit in range(16):
                    if transfers[v] & (1 << bit):
                        suffix[bit] ^= values[v]
            else:
                for u in src:
                    transfers[u] ^= transfers[v]
            transfers[v] = 0
            extend(pure, (values[u] for u in src if values[u] & ~LINEAR == 0))
            for i, t in enumerate(TIERS):
                earlier[i] -= sum(a > t for a in addrs)

        residual = [a ^ b for a, b in zip(target, suffix)]
        check = [0] * 16
        live = states[cut]
        for v in live.values():
            for bit in range(16):
                if transfers[v] & (1 << bit):
                    check[bit] ^= values[v]
        assert residual == check, (path, cut)
        demands = list(pure.values())
        modes = ((all_products, target), ({}, target), ({}, residual))
        results = []
        for mode, (base, want) in enumerate(modes):
            base = base.copy()
            if mode == 1:
                extend(base, suffix)
            total = base.copy()
            extend(total, demands + want)
            row = [len(total) - len(base)]
            for i, t in enumerate(TIERS):
                cheap = base.copy()
                extend(cheap, (values[v] for a, v in live.items() if a <= t))
                ref = len(cheap)
                extend(cheap, demands + want)
                row.append(earlier[i] + len(cheap) - ref)
            assert all(n <= a for n, a in zip(row[1:], actual)), (path, cut, mode)
            results.append(row)
        assert all(a <= b <= c for a, b, c in zip(*results)), (path, cut)
        paid_floors = []
        for i, (t, free) in enumerate(zip(TIERS, low_products)):
            basis = free.copy()
            extend(basis, (values[v] for a, v in live.items() if a <= t))
            ref = len(basis)
            extend(basis, demands + target)
            paid = earlier[i] + len(basis) - ref
            assert results[0][i+1] <= paid <= actual[i]
            paid_floors.append(paid)
            if paid > results[0][i+1]:
                strict_paid[i].append((cut, results[0][i+1], paid))
        paid_barriers = []
        for report_idx, i in enumerate((3, 4)):
            barrier = [earlier[i] + n for n in
                       barrier_floors(ops, cut, memory, outputs, values, live, TIERS[i])]
            assert paid_floors[i] <= barrier[0] <= barrier[1] <= barrier[2] <= actual[i]
            if barrier[-1] > paid_floors[i]:
                barrier_strict[report_idx].append((cut, paid_floors[i], barrier))
            paid_barriers.append(barrier)
            if barrier[-1] == actual[i]:
                earliest_at_budget[report_idx] = cut
        if critical_paid is None and len(pure) == 32:
            critical_paid = (paid_floors, paid_barriers)
            critical_linear = []
            for threshold in (16, 25):
                cut_linear = {}
                extend(cut_linear, (values[v] & LINEAR for a, v in live.items()
                                    if a <= threshold))
                critical_linear.append(32 - len(cut_linear))
        records.append((cut, len(pure), results))
    critical = next((r for r in records if r[1] == 32), None)
    maxima = [[max(r[2][m][i] for r in records) for i in range(7)] for m in range(3)]
    gains = [sum(r[2][m][0] > r[2][0][0] for r in records) for m in (1, 2)]
    print(path.name, score, 'critical', critical, 'maxima', maxima, 'width gains', gains,
          'cheap-product critical', critical_paid,
          'strict paid', [len(s) for s in strict_paid],
          'R25 paid gains', strict_paid[4][-2:],
          'barrier gains R16/R25', [len(s) for s in barrier_strict],
          'first barrier R25 gains', barrier_strict[1][-2:],
          'earliest attained R16/R25', earliest_at_budget,
          'linear deficits R16/R25', critical_linear, 'actual', actual, flush=True)
    return critical, maxima, gains


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alternating', action='store_true',
                        help='Project away the square terms, as in Lean qOfPoly.')
    parser.add_argument('paths', nargs='+', type=Path)
    args = parser.parse_args()
    for path in args.paths:
        replay(path, squares=not args.alternating)
