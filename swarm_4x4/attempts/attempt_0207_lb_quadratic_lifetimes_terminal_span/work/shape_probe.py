"""Optimistic window rank bound with output rectangle incidence."""
from functools import cache
from itertools import combinations

FULL = 65535
RECTS = []
for a in range(16):
    for b in range(16):
        mask = sum(b << (4*i) for i in range(4) if a >> i & 1)
        RECTS.append((4*(a.bit_count()+b.bit_count()),mask))

@cache
def bounds(mask):
    out = [32] * (mask.bit_count()+1)
    for dim, rect in RECTS:
        n = (mask & rect).bit_count()
        out[n] = min(out[n], dim)
    for i in range(len(out)-2,-1,-1):
        out[i] = min(out[i],out[i+1])
    return out

@cache
def need(mask, q):
    b = bounds(mask)
    return min(max(0, b[len(b)-1-e]+e-4-q) for e in range(min(4+q,len(b)-1)+1))

def prefix(mask):
    return max(0, bounds(mask)[-1]-4)

def masks(k):
    return [sum(1<<i for i in s) for s in combinations(range(16),k)]

def single(q, k):
    return min(prefix(mask)+need(FULL^mask,q) for mask in masks(k))

def double(q,k, j):
    return min(prefix(a) + min(need(b-a,x) + need(FULL-b,q-x) for x in range(q+1))
        for b in masks(j) for ss in combinations([i for i in range(16) if b>>i&1],k)
        for a in [sum(1<<i for i in ss)])

if __name__=='__main__':
    for q in range(4):
        print(q, 'single', [single(q,k) for k in range(2,13)], flush=True)
        print(q, 'double', [double(q,3,j) for j in (7,8,9,10)], flush=True)
