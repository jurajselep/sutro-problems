from itertools import combinations
from functools import reduce
from operator import xor

def mul(a, b):
    x = 0
    while b:
        if b & 1:
            x ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return x

inv = {a: next(b for b in range(1, 16) if mul(a, b) == 1) for a in range(1, 16)}
pairs = {}
for tag in range(1, 16):
    support = [a for a in inv if (tag & a).bit_count() % 2]
    triples = [t for t in combinations(support, 3) if reduce(xor, [inv[a] for a in t]) == 0]
    assert triples
    pairs[tag] = triples
print('Inverse-zero triples for each tag:', {t: len(v) for t,v in pairs.items()})
rows = [list(map(int, s.split())) for s in open('work/rows443')]
for row in rows:
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,q = row
    upper = min((n0+m4+36+2*q)//2, 4+m4+n1+q, r9+c+n1+q-22)
    slack = 4*upper + 8*p - 480
    print(c,p,upper,slack)
