from itertools import product
from collections import Counter

def selectors(tags):
    return [tuple((f&t).bit_count()%2 for t in tags) for f in range(1,16)]

def nullity(bits):
    if all(bits):
        return 2 if len(bits)%2==0 else 1
    start = bits.index(0)
    defect=run=0
    for bit in bits[start+1:]+bits[:start+1]:
        if bit:
            run+=1
        else:
            defect += run>0 and run%2==0
            run=0
    return defect

def words(n,tags=(),dim=0):
    if len(tags)==n:
        if tags[0]!=tags[-1]:
            yield tags,dim
        return
    for t in range(1,(1<<dim)+(dim<4)):
        if not tags or tags[-1]!=t:
            yield from words(n,tags+(t,),dim+(t==(1<<dim)))

for n in (3,4,5,6,7):
    counts=Counter()
    examples={}
    for tags,dim in words(n):
        patterns=selectors(tags)
        j=sum(map(nullity,patterns))
        if j<=2:
            key=(dim,j,any(not any(b) for b in patterns))
            counts[key]+=1
            examples.setdefault(key,tags)
    print(n,sorted(counts.items()),examples)

def mul(a,b):
    out=0
    while b:
        if b&1: out^=a
        b>>=1
        a<<=1
        if a&16: a^=19
    return out

bases=[]
for b,c,d in product(range(1,16), repeat=3):
    if len({((i&1)*1)^(((i>>1)&1)*b)^(((i>>2)&1)*c)^(((i>>3)&1)*d) for i in range(16)})==16:
        if mul(mul(b,c),d)==1: bases.append((b,c,d))
print('exceptional weighted hexagons with first weight 1:',len(bases),bases[:8])
