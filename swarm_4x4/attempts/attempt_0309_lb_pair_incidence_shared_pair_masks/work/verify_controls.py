"""Check explicit clean weighted-singular cycles with zero projection loss."""
from inventory_probe import mul

inverse = [0] + [next(y for y in range(1,16) if mul[x][y] == 1)
                 for x in range(1,16)]

def rank(matrix):
    if not matrix:
        return 0
    rows = [list(row) for row in matrix]
    used = 0
    for col in range(len(rows[0])):
        pivot = next((p for p in range(used,len(rows)) if rows[p][col]),None)
        if pivot is None:
            continue
        rows[used], rows[pivot] = rows[pivot], rows[used]
        for p in range(used+1,len(rows)):
            scalar = mul[rows[p][col]][inverse[rows[used][col]]]
            rows[p] = [a ^ mul[scalar][b] for a,b in zip(rows[p],rows[used])]
        used += 1
    return used

def adjacency(values):
    n = len(values)
    rows = [[0]*n for _ in values]
    for i,v in enumerate(values):
        j = (i+1)%n
        rows[i][j] = rows[j][i] = v
    return rows

def check(tags, weights):
    n = len(tags)
    assert len(set(weights)) == 16 and weights[0] == 0
    assert all(weights[x ^ y] == weights[x] ^ weights[y]
               for x in range(16) for y in range(16))
    weighted = adjacency([weights[t] for t in tags])
    assert rank(weighted) == n-2
    for f in range(1,16):
        binary = adjacency([(f & t).bit_count() % 2 for t in tags])
        inactive = [i for i,row in enumerate(binary) if not any(row)]
        assert rank(binary) == n-len(inactive)
        assert rank([weighted[i] for i in inactive]) == len(inactive)
    print(n, 'weighted nullity 2; active nullity and projection loss both 0 on all characters')

check((1,2,1,3,1,4,1,8),(0,1,2,3,9,8,11,10,14,15,12,13,7,6,5,4))
check((1,2,1,2,1,3,1,4,1,8),(0,1,2,3,4,5,6,7,11,10,9,8,15,14,13,12))
