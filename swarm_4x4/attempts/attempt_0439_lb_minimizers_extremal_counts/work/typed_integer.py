"""Relax typed entry inventories, leaving output labels and cut placement free."""
from collections import Counter
from itertools import product

SIDE = 4
FULL = (1 << 16) - 1
# Rectangles of each linear dimension, largest dimensions last.
RECTANGLES = sorted(
    (4 * (r.bit_count() + c.bit_count()),
     sum(1 << (4*i+j) for i,j in product(range(4), repeat=2) if r>>i&1 and c>>j&1))
    for r,c in product(range(16), repeat=2)
)

def shape_table():
    # NumPy vectorization avoids enumerating the same rectangle for every budget.
    import numpy as np
    popcount = np.fromiter((i.bit_count() for i in range(1<<16)), np.uint8)
    masks = np.arange(1 << 16)
    table = np.full((8, 1<<16), 32, dtype=np.int8)
    for dim, rect in reversed(RECTANGLES):
        missed = popcount[masks ^ (masks & rect)]
        for budget in range(8):
            table[budget, missed <= budget] = dim
    return table

def inventories(table, q):
    # The first interval starts from inputs. Later intervals may use four
    # cheap entry quadratics plus one high entry quadratic per high port.
    import numpy as np
    first = np.maximum(0, table[0]-4)
    later = [np.maximum(0, table[4+h]-4-h) for h in range(q+1)]
    return first, later

def pair_minima(table,q):
    first, later = inventories(table,q)
    result = {}
    for a in range(1,16):
        best = [100]*17
        for x in range(1,FULL):
            if x.bit_count() != a:
                continue
            rem = FULL ^ x
            y = rem
            while y:
                b = a+y.bit_count()
                z = rem ^ y
                cost = int(first[x]) + min(int(later[h][y])+int(later[q-h][z]) for h in range(q+1))
                best[b] = min(best[b],cost)
                y = (y-1)&rem
        result.update({(a,b):best[b] for b in range(a+1,17)})
    return result

if __name__ == '__main__':
    table = shape_table()
    for q in range(4):
        result = pair_minima(table,q)
        optimum = max(result.values())
        print(q, '7/12 floor', result[7,12], 'strongest independent pair floor', optimum,
              [k for k,v in result.items() if v==optimum], flush=True)
