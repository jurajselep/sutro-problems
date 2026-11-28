"""Minimum common high-port support across all cuts, solved with subspace checks."""
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

from trace_ports import build, insert, bits


def quotient(basis, value):
    for pivot, vector in basis:
        if value & (1 << (pivot - 1)):
            value ^= vector
    return value


def direct_witness(cut, denied, states, packed, events, ends, kinds, quad, tier, last):
    free = {v for a, v in states[cut].items() if a <= tier}
    free.update(v for v in kinds if v > cut and kinds[v] == 'mul')
    live = {v for j, a, v in events if j > cut and states[cut].get(a) == v}
    assert denied in live - free
    others = free | (live - {denied})
    basis = {}
    for v in others:
        insert(basis, packed[v])
    table = sorted(basis.items(), reverse=True)
    candidates = set(ends)
    candidates.update(v for j, _, v in events if cut < j < last and not quad[v])
    target = next(v for v in sorted(candidates) if quotient(table, packed[v]))
    pivot = quotient(table, packed[target]).bit_length() - 1
    max_bits = max(vec.bit_length() for vec in packed.values())
    dual = sum(((quotient(table, 1 << i) >> pivot) & 1) << i for i in range(max_bits))
    parity = lambda n: (dual & packed[n]).bit_count() % 2
    assert parity(target) == parity(denied) == 1
    assert all(parity(v) == 0 for v in others)
    read, address, _ = next((j, a, v) for j, a, v in events if j > cut and v == denied)
    assert address > tier and states[cut][address] == denied
    return {'cut': cut, 'producer': denied, 'read': read, 'address': address, 'target': target,
            'dual': hex(dual)}


def profile(path, tier, *, certificate=None):
    score, states, args, kinds, dsts, quad, ends, linear = build(path, with_linear=True)
    packed = {v: quad[v] << 32 | linear[v] for v in quad}
    last = len(args) + 1
    events = [(j, a, v) for j, operands in args.items() for v, a in operands]
    events.extend((last, dsts[v], v) for v in ends)
    high = sorted({v for _, a, v in events if a > tier})
    cuts = []
    for cut, state in enumerate(states):
        free = [packed[v] for a, v in state.items() if a <= tier]
        free.extend(packed[v] for v in kinds if v > cut and kinds[v] == 'mul')
        base = {}
        for v in free:
            insert(base, v)
        table = sorted(base.items(), reverse=True)
        demand_basis = {}
        for v in ends:
            insert(demand_basis, quotient(table, packed[v]))
        for j, a, v in events:
            if cut < j < last and not quad[v]:
                insert(demand_basis, quotient(table, packed[v]))
        if not demand_basis:
            continue
        live = {v for j, a, v in events if cut < j and state.get(a) == v}
        projected = {i: quotient(table, packed[v]) for i, v in enumerate(high) if v in live}
        projected = {i: vec for i, vec in projected.items() if vec}
        cuts.append((cut, sum(1 << i for i in projected), projected, tuple(demand_basis.values())))
    # Test the most restrictive cuts first, so infeasible subsets fail quickly.
    cuts.sort(key=lambda row: (row[1].bit_count() - len(row[3]), row[0]))

    @lru_cache(maxsize=None)
    def allowed(cut_index, ports):
        _, mask, projected, demand = cuts[cut_index]
        assert ports & ~mask == 0
        if ports.bit_count() < len(demand):
            return False
        span = {}
        for i in bits(ports):
            insert(span, projected[i])
        table = sorted(span.items(), reverse=True)
        return all(quotient(table, d) == 0 for d in demand)

    def violation(mask):
        return next((cut for i, (cut, live, _, _) in enumerate(cuts)
                     if not allowed(i, mask & live)), None)

    all_ports = (1 << len(high)) - 1
    assert violation(all_ports) is None
    unique_witness = {i: fail for i in range(len(high))
                      if (fail := violation(all_ports ^ (1 << i))) is not None}
    forced = sum(1 << i for i in unique_witness)
    witnesses = [direct_witness(cut, high[idx], states, packed, events, ends, kinds, quad, tier, last)
                 for idx, cut in unique_witness.items()]
    # An instruction's operand addresses and an exit's distinct slots identify
    # physical read events. Versions at equal addresses have separate events.
    assert len({(row['read'], row['address']) for row in witnesses}) == len(witnesses)
    if certificate is not None:
        certificate.write_text(json.dumps(witnesses, indent=2) + '\n')
    tested = 0
    for n in range(len(high) - forced.bit_count() + 1):
        for others in combinations(bits(all_ports ^ forced), n):
            selected = forced | sum(1 << i for i in others)
            tested += 1
            if violation(selected) is None:
                print(path.name, score, tier, 'nversions', len(high), 'forced', len(unique_witness),
                      'optimum', selected.bit_count(), 'tested', tested,
                      'forced_producer:cut', [(high[i], unique_witness[i]) for i in unique_witness])
                return
    raise AssertionError('full support must work')


if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        profile(path, 25, certificate=Path(__file__).parent / (path.stem + "-duals.json"))
