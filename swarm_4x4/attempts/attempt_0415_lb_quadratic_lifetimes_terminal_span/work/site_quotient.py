"""Fixed-suffix quotient by actual cheap products and cheap cut values.
Keep the exact demand signature of each paid read as a rank-one channel.
"""
from pathlib import Path
import argparse
from itertools import combinations
from matmul import score_4x4

LINEAR = (1 << 32) - 1

def insert(basis, value):
    while value:
        pivot = value.bit_length()-1
        if pivot not in basis:
            basis[pivot] = value
            return
        value ^= basis[pivot]

def reduce(basis, value):
    for pivot in sorted(basis, reverse=True):
        if value >> pivot & 1:
            value ^= basis[pivot]
    return value

def product(a, b):
    if not a or not b:
        return 0
    assert (a | b) & ~LINEAR == 0
    out = 0
    for i in range(32):
        if a >> i & 1:
            for j in range(32):
                if b >> j & 1 and i != j:
                    out ^= 1 << (32 + 32 * min(i,j) + max(i,j))
    return out

def replay(path):
    ir = path.read_text()
    lines = ir.strip().splitlines()
    inputs, outputs = [list(map(int, l.split(','))) for l in (lines[0], lines[-1])]
    mem = {a: 1 << i for i, a in enumerate(inputs)}
    states, ops = [mem.copy()], []
    score = score_4x4(ir)
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        a, *tail = (mem[x] for x in src)
        val = (product(a, tail[0]) if op == 'mul' else
               a if op == 'copy' else a ^ tail[0])
        ops.append((op, dst, src))
        mem[dst] = val
        states.append(mem.copy())
    return score, states, ops, outputs

def minimum_sites(signatures, columns, lower):
    """Exact among the fixed suffix sites, allowing arbitrary paid payloads."""
    distinct = sorted(set(signatures) - {0})
    for count in range(lower, len(distinct) + 1):
        for subset in combinations(distinct, count):
            basis = {}
            for s in subset:
                insert(basis, s)
            if all(reduce(basis, d) == 0 for d in columns):
                return count
    raise AssertionError("all actual sites must cover")

def backward_signatures(states, ops, outputs, cut, tier):
    """Independent transfer calculation on physical read-before-write versions."""
    pending = {}
    paid = []
    demand = sum(states[ix][a] <= LINEAR
                 for ix in range(cut, len(ops)) for a in ops[ix][2]) + len(outputs)

    def observe(a, mask):
        if a <= tier:
            pending[a] = pending.get(a, 0) ^ mask
        else:
            paid.append(mask)

    for a in reversed(outputs):
        demand -= 1
        observe(a, 1 << demand)
    for ix in range(len(ops) - 1, cut - 1, -1):
        op, dst, sources = ops[ix]
        flow = pending.pop(dst, 0) if dst <= tier else 0
        for a in reversed(sources):
            mask = 0 if op == 'mul' else flow
            if states[ix][a] <= LINEAR:
                demand -= 1
                mask ^= 1 << demand
            observe(a, mask)
    assert demand == 0
    return list(reversed(paid))

def cut_bound(states, ops, outputs, cut, tier, exact=False):
    # The quotient coefficients of cheap cut values vanish independently in every demand.
    cheap = {}
    for a, value in states[cut].items():
        if a <= tier:
            insert(cheap, value)

    shadow, flow = {}, {}
    channels, demand_flow, residual = [], [], []
    pure = {}
    def read(a, actual):
        if a <= tier:
            return shadow.get(a, 0), flow.get(a, 0)
        idx = len(channels)
        channels.append(reduce(cheap, actual))
        return 0, 1 << idx

    def demand(actual, free, mask):
        demand_flow.append(mask)
        residual.append(reduce(cheap, actual ^ free))

    for ix in range(cut, len(ops)):
        op, dst, sources = ops[ix]
        free, mask = 0, 0
        for a in sources:
            actual = states[ix][a]
            sh, fl = read(a, actual)
            if actual & ~LINEAR == 0:
                insert(pure, actual)
                demand(actual, sh, fl)
            free ^= sh
            mask ^= fl
        if dst <= tier:
            shadow[dst] = states[ix+1][dst] if op == 'mul' else free
            flow[dst] = 0 if op == 'mul' else mask

    for a in outputs:
        actual = states[-1][a]
        sh, fl = read(a, actual)
        demand(actual, sh, fl)

    signatures = [0] * len(channels)
    coordinate_demands = {}
    value_basis = {}
    for i, (value, mask) in enumerate(zip(residual, demand_flow)):
        calculated = 0
        while mask:
            bit = mask & -mask
            idx = bit.bit_length()-1
            signatures[idx] |= 1 << i
            calculated ^= channels[idx]
            mask ^= bit
        assert value == calculated
        insert(value_basis, value)
        while value:
            bit = value & -value
            coordinate_demands[bit] = coordinate_demands.get(bit, 0) | (1 << i)
            value ^= bit

    assert signatures == backward_signatures(states, ops, outputs, cut, tier)

    def necessary(signatures):
        forced = []
        for idx, sig in enumerate(signatures):
            if not sig:
                continue
            available = {}
            for j, v in enumerate(signatures):
                if j != idx:
                    insert(available, v)
            if any(reduce(available, d) for d in coordinate_demands.values()):
                forced.append(sig)
        return forced

    def bound_after(forced):
        # Quotient out the indispensable signatures before charging additional rank.
        forced_basis = {}
        for sig in forced:
            insert(forced_basis, sig)
        remaining = forced_basis.copy()
        for d in coordinate_demands.values():
            insert(remaining, d)
        return len(forced) + len(remaining) - len(forced_basis)

    forced = necessary(signatures)
    bound = bound_after(forced)
    # Interchangeable sites form one class. A necessary class consumes one read
    # even where none of its individual members is indispensable.
    class_bound = bound_after(necessary(sorted(set(signatures))))
    covered = class_bound
    if exact:
        demand_basis = {}
        for d in coordinate_demands.values():
            insert(demand_basis, d)
        covered = minimum_sites(signatures, demand_basis.values(), class_bound)
    # The ordinary quotient generously credits every quadratic actually
    # generated by suffix operands, regardless of subsequent reads.
    unrestricted = cheap.copy()
    for ix in range(cut, len(ops)):
        op, dst, _ = ops[ix]
        if op == 'mul':
            insert(unrestricted, states[ix+1][dst])
    quotient_base = len(unrestricted)
    for value in pure.values():
        insert(unrestricted, value)
    for addr in outputs:
        insert(unrestricted, states[-1][addr])
    quotient = len(unrestricted) - quotient_base
    assert quotient <= len(value_basis) <= bound <= class_bound <= covered <= len(channels)
    return (len(pure), len(value_basis), bound, len(channels), len(forced),
            covered, class_bound, quotient)

def probe(path, exact=False):
    score, states, ops, outputs = replay(path)
    results = {}
    for tier in (4, 9, 16, 25):
        prefix = 0
        records = []
        for cut in range(len(states)):
            rank, pooled, bound, actual, forced, cover, classes, quotient = cut_bound(
                states, ops, outputs, cut, tier, exact and tier == 25)
            records.append((cut, rank, prefix+pooled, prefix+bound, prefix+actual, forced, prefix+cover, prefix+classes, prefix+quotient))
            if cut < len(ops):
                prefix += sum(a > tier for a in ops[cut][2])
        critical = [r for r in records if r[1] == 32][-1]
        best = max(records, key=lambda r: (r[3]-r[2], -r[0]))
        results[tier] = {'critical':critical,'max_gain':best,
                         'stricter':sum(r[2]<r[3] for r in records),
                         'class_stricter':sum(r[3]<r[7] for r in records),
                         'exact_stricter':sum(r[7]<r[6] for r in records)}
    print(path,score,results,flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact', action='store_true')
    parser.add_argument('paths', nargs='+', type=Path)
    args = parser.parse_args()
    for path in args.paths:
        probe(path, exact=args.exact)
