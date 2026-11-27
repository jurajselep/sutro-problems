"""Probe the cut before the suffix multiplication-operand span first drops."""
from pathlib import Path
import sys
from dependency_paths import bits, build, insert, rank_mod


def pair_contraction(q, dual):
    result = 0
    for term in bits(q):
        i, j = divmod(term, 32)
        if dual >> i & 1:
            result ^= 1 << j
        if dual >> j & 1:
            result ^= 1 << i
    return result


def orthogonal(basis):
    free = next(i for i in range(32) if i + 1 not in basis)
    value = 1 << free
    for k, row in sorted(basis.items()):
        value ^= ((value & row).bit_count() & 1) << (k - 1)
    assert value and all((value & row).bit_count() % 2 == 0 for row in basis.values())
    return value


def profile(path):
    _, states, args, kinds, _, quad, ends, linear = build(path, with_linear=True)
    basis = {}
    for v in reversed(kinds):
        if kinds[v] != 'mul' or not quad[v]:
            continue
        old = basis.copy()
        for u, _ in args[v]:
            insert(basis, linear[u])
        if len(basis) == 32:
            critical, dual = v, orthogonal(old)
            break
    cut = critical - 1
    later_args = {u for v, reads in args.items() if v > cut for u, _ in reads}
    needed = set(states[cut].values()) & (later_args | set(ends))
    new_products = [pair_contraction(quad[v], dual) for v in kinds
                    if v > cut and kinds[v] == 'mul']
    assert sum(bool(q) for q in new_products) == 1
    critical_form = new_products[0]
    assert rank_mod([], [pair_contraction(quad[v], dual) for v in ends]) >= 4
    qrank = rank_mod([critical_form], [pair_contraction(quad[v], dual) for v in needed])
    joint = [linear[v] << 32 | pair_contraction(quad[v], dual) for v in needed]
    jrank = rank_mod([critical_form], joint)
    assert qrank >= 3 and jrank == qrank + 32
    assert len(needed) >= jrank >= 35
    ports = {a for a, value in states[cut].items() if value in needed and a > 25}
    reads = sum(a > 25 for v, operands in args.items() if v > cut for _, a in operands)
    exits = sum(a > 25 for a, v in states[-1].items() if v in ends)
    assert 10 <= len(ports) <= reads + exits
    return critical, 32 - len(old), qrank, jrank, len(needed), len(ports), reads + exits


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        path = Path(arg)
        print(path.name, profile(path))
