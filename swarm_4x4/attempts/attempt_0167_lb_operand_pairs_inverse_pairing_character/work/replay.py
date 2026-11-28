"""Check actual 32-dimensional leaf pairings via independent binary matrix construction."""
from pathlib import Path
from functools import reduce
from operator import xor
from collections import Counter
from random import Random
from time import perf_counter
import json
start=perf_counter()
def mul(a,b):
    s=0
    for k in range(4):
        if b&1:s^=a
        a=(a<<1)^(19 if a&8 else 0);b>>=1
    return s
iv=[0]+[next(g for g in range(1,16) if mul(f,g)==1) for f in range(1,16)]
def bit(a,b):return (a&b).bit_count()%2
def entry(f,i,j):
    if i>=16 and j<16:return entry(f,j,i)
    if i>=16 or j<16 or i%4!=(j-16)//4:return 0
    a,b=i//4,(j-16)%4
    # Transpose the 4-by-4 inverse companion block.
    return mul(iv[f],1<<a)>>b & 1
masks=[[sum(entry(f,i,j)<<j for j in range(32)) for i in range(32)] for f in range(16)]
def pairing(f,u,v):
    return bit(v,sum(bit(r,u)<<k for k,r in enumerate(masks[f])))
rng=Random(167)
for _ in range(256):
    u,v=rng.getrandbits(32),rng.getrandbits(32)
    la=sum(pairing(f,u,v)<<k for k,f in enumerate([1,9,13,15]))
    for f in range(16):assert pairing(f,u,v)==bit(la,iv[f])
hist={t:dict(sorted(Counter(sum(bit(f,t) and not bit(l,iv[f]) for f in range(1,16)) for l in range(16)).items())) for t in range(1,16)}
assert all(h=={2:2,3:4,4:5,5:4,8:1} for h in hist.values())
out={'inverse':iv,'actual_pairing_checks':4096,'masks_checked':240,'failures_histogram_per_nonzero_tag':hist[1],
'seconds':perf_counter()-start}
Path(__file__).with_name('replay.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
