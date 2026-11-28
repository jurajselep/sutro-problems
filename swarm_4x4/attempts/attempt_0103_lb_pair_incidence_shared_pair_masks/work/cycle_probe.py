from collections import Counter

def allowed(mask, n, cycle):
    bit = [mask >> i & 1 for i in range(n)]
    if cycle:
        if all(bit): return False
        j = bit.index(0)
        bit = bit[j+1:] + bit[:j+1]
    run = 0
    for b in bit + [0]:
        if b: run += 1
        elif run:
            if run % 2 == 0: return False
            run = 0
    return True

def adjacency_full_rank(mask, n):
    rows = [0] * n
    for i in range(n):
        j = (i + 1) % n
        if mask >> i & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    active = sum(row != 0 for row in rows)
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots) == active

# Enumerate all row spaces of binary character patterns of length n.
def subspaces(n):
    spaces = {frozenset({0})}
    good = [m for m in range(1,1<<n) if allowed(m,n,True)]
    for rank in range(1,5):
        nxt = set()
        for s in spaces:
            for m in good:
                if m not in s:
                    t = s | {m ^ a for a in s}
                    if all(allowed(a,n,True) for a in t):
                        nxt.add(frozenset(t))
        for s in nxt:
            cols = [tuple(a >> i & 1 for a in sorted(s)) for i in range(n)]
            if all(any(c) and c != cols[i-1] for i,c in enumerate(cols)):
                yield rank, s
        spaces = nxt

for n in range(3,9):
    assert all(allowed(m, n, True) == adjacency_full_rank(m, n) for m in range(1 << n))
    cnt = Counter()
    for rank,s in subspaces(n):
        cnt[rank]+=1
        if n==4: print('four-cycle', rank, sorted(s), 'inactive', (16>>rank)-1)
    print(n,dict(cnt),flush=True)
