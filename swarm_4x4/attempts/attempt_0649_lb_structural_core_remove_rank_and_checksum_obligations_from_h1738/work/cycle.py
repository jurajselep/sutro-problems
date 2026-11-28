"""Eliminate parity pivots before applying the integer inventory constraints."""
import json
import random
from families import w

def indices(n):
    while n:
        bit = n & -n
        yield bit.bit_length() - 1
        n ^= bit

def reduce(encoder, pairs, lines, leaves, ends, inventory):
    n = len(pairs)
    one = 1 << n
    mask = one - 1
    equations = [sum(1 << i for i in ids) for label, ids in ends.items() if label not in leaves]
    for t, amount in inventory.items():
        equations.append(sum(1 << i for i,line in enumerate(lines) if t in line) | ((amount % 2) << n))
    equations.append(mask | one)  # 21 pairs
    basis = {}
    for equation in equations:
        row = equation
        for pivot, known in basis.items():
            if row & (1 << pivot):
                row ^= known
        if not row & mask:
            assert row == 0
            continue
        pivot = min(indices(row & mask))
        for old in basis:
            if basis[old] & (1 << pivot):
                basis[old] ^= row
        basis[pivot] = row
    # The complement of the pivot columns parameterizes the complete affine solution set.
    coefficients = {p: (row ^ (1 << p)) for p, row in basis.items()}
    free_mask = mask ^ sum(1 << p for p in basis)
    assert all((f & mask & ~free_mask) == 0 for f in coefficients.values())
    rng = random.Random(1738)
    for _ in range(2000):
        values = (rng.getrandbits(n) & free_mask) | one
        values |= sum(((f & values).bit_count() % 2) << p for p, f in coefficients.items())
        assert all((values & e).bit_count() % 2 == 0 for e in equations)
    for p, formula in coefficients.items():
        terms = [encoder.bits[k][0] for k in indices(formula & mask)]
        while len(terms) > 1:
            terms = [encoder.gate('xor', terms[i], terms[i+1]) if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)]
        bit = terms[0] if terms else -1
        encoder.bits[p][0] = -bit if formula & one else bit
    stats = {'equations':len(equations), 'rank':len(basis), 'free':free_mask.bit_count(), 'random_checks':2000}
    (w/'cycle-reduction.json').write_text(json.dumps(stats)+'\n')
