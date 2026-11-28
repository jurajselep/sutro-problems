"""Cover all binary tags of rank other than one with annihilators of left translates."""
from collections import Counter
from functools import reduce
from operator import xor

def row(a, i):
    return a >> (4*i) & 15

def mul(a, b):
    return sum(reduce(xor, (row(b,j) for j in range(4) if row(a,i)>>j & 1),0) << (4*i) for i in range(4))

def rank(a):
    span={0}
    for i in range(4):
        span |= {v ^ row(a,i) for v in span}
    return len(span).bit_length()-1

unit=0x8421
comp=0x4298
basis=[unit, comp, mul(comp,comp),mul(comp,mul(comp,comp))]
spread=[reduce(xor,(b for j,b in enumerate(basis) if k>>j & 1),0) for k in range(16)]
width=1<<16
allbits=(1<<width)-1
bit_masks=[allbits//((1<<(1<<j))+1) << (1<<j) for j in range(16)]
def form(x):
    return reduce(xor,(m for j,m in enumerate(bit_masks) if x>>j & 1),0)
def null(a):
    return allbits ^ reduce(int.__or__, (form(mul(a,b)) for b in basis))
gl=[a for a in range(width) if rank(a)==4]
live=set(gl)
uncovered=allbits ^ sum(1<<a for a in range(width) if rank(a)==1)
masks={}
while live:
    a=min(live)
    masks[a]=null(a)
    live.difference_update(mul(a,b) for b in spread[1:])
chosen=[]
while uncovered:
    a=max(masks, key=lambda a:(uncovered&masks[a]).bit_count())
    assert uncovered&masks[a]
    chosen.append(a)
    uncovered &= ~masks[a]
    del masks[a]
def inv(a):
    return next(b for b in gl if mul(a,b)==unit)
print('translates',len(chosen))
print('pairs', [(a,inv(a)) for a in chosen])
print('annihilator ranks', Counter(rank(a) for a in range(width) if all((a&b).bit_count()%2==0 for b in basis)))
