"""Search terminal product orders using ranks of exact coefficient vectors."""
from functools import cache
from itertools import combinations

USES = (((0,1),(3,1)), ((2,1),(3,-1)), ((1,1),(3,1)),
        ((0,1),(2,1)), ((0,-1),(1,1)), ((3,1),), ((0,1),))

def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length() - 1
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return len(pivots)

def search(usage, expensive, parked=0, park_after=0):
    """Park a subset of one output's product terms in one external cell."""
    n = len(usage)
    full = (1 << n) - 1
    masks = [sum(1 << k for k, users in enumerate(usage) if any(o == j for o, _ in users))
             for j in range(4)]
    active_masks = masks.copy()
    active_masks[0] ^= parked
    assert not (parked & ~masks[0])

    @cache
    def go(done):
        if done == full:
            return ()
        rows = []
        for j, mask in enumerate(masks):
            if j in expensive and done & mask == mask:
                continue
            if park_after and done & park_after == park_after:
                mask = active_masks[j]
            rows.append(done & mask)
        if gf2_rank(rows) >= 4:
            return None
        for k in range(n):
            if done >> k & 1:
                continue
            future = go(done | (1 << k))
            if future is not None:
                return (k, *future)
        return None

    return go(0), go.cache_info().currsize

if __name__ == '__main__':
    for high in range(4):
        print('56 products, no carry, high output', high, search(USES * 2, {high}))
    for size in range(1, 8):
        for terms in combinations((0, 3, 4, 6, 7, 10, 11, 13), size):
            mask = sum(1 << k for k in terms)
            order, states = search(USES * 2, set(), mask, mask)
            if order is not None:
                print('park terms', terms, 'order', order, 'states', states)
                break
        else:
            continue
        break
