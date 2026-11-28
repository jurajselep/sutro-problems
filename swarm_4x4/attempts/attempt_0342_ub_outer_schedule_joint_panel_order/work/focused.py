"""Rank-constrained linear extensions of one mixed tail boundary."""
from itertools import permutations
import probe

LO, HI = 121,137
MOVING_PRODUCTS = tuple(i for i in range(LO,HI) if probe.ops[i].code == 'mul')

def bit(i):
    return 1 << (i-LO) if LO <= i < HI else 0

def family():
    for ps in permutations(MOVING_PRODUCTS):
        # Keep the first two column-1 products, fixed before this window.
        # Pull the row-1 column-0 product across the C[2,1] final reduction.
        # No other column-0 product crosses before either remaining column-1 product.
        if ps.index(129) > ps.index(125) or ps.index(121) > ps.index(125):
            continue
        if any(ps.index(i) < ps.index(125) for i in (128,131,132)):
            continue
        yield ps

def extensions(ps):
    deps = [sum(bit(j) for j in probe.deps[i]) for i in range(LO,HI)]
    for a,b in zip(ps,ps[1:]):
        deps[b-LO] |= bit(a)
    deps[124-LO] |= bit(129)
    finish=(1<<(HI-LO))-1
    prefix = []
    def rec(mask):
        if mask == finish:
            yield (ps, tuple(prefix)), probe.identity[:LO]+tuple(prefix)+probe.identity[HI:]
            return
        if len(prefix) >= 8 and not mask & bit(129):
            return  # A[1,3] must actually be released earlier.
        candidates = finish ^ mask
        while candidates:
            move = candidates & -candidates
            candidates ^= move
            idx = move.bit_length()-1
            if not deps[idx] & ~mask:
                prefix.append(LO+idx)
                yield from rec(mask | move)
                prefix.pop()
    yield from rec(0)

def counts(ps):
    return sum(1 for _ in extensions(ps))

if __name__ == '__main__':
    from collections import Counter
    print(Counter(counts(ps) for ps in family()))
