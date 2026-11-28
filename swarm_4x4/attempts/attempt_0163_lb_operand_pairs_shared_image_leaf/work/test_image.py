"""Independent exact F2 check on a corank-one active 33-vertex support and 64 changes of output basis."""
from random import Random
from pathlib import Path
import json
from time import perf_counter
started=perf_counter()
N=33; W=32
def parity(x):return x.bit_count()%2
def apply(M,x):return sum(parity(row&x)<<i for i,row in enumerate(M))
def transpose(M,width):return [sum((rows>>i&1)<<j for j,rows in enumerate(M)) for i in range(width)]
def mul(M,A):return [reduce_xor(row, A) for row in M]
def reduce_xor(mask, rows):
    v=0
    while mask:
        low=mask&-mask;v^=rows[low.bit_length()-1];mask-=low
    return v
def inverse(M):
    n=len(M);aug=[v|(1<<(i+n)) for i,v in enumerate(M)]
    for i in range(n):
        k=next(x for x in range(i,n) if aug[x]>>i&1)
        aug[k],aug[i]=aug[i],aug[k]
        for j in range(n):
            if i!=j and aug[j]>>i&1:aug[j]^=aug[i]
    assert [v&((1<<n)-1) for v in aug]==[1<<i for i in range(n)]
    return [v>>n for v in aug]
def rank(M):
    base={}
    for x in M:
        while x:
            j=x.bit_length()-1
            if j not in base:base[j]=x;break
            x^=base[j]
    return len(base)
def peer(i):return 16+4*(i%4)+i//4 if i<16 else 4*((i-16)%4)+(i-16)//4
M=[1<<peer(i) for i in range(W)]+[1<<16]
M[16]|=1<<32
null=(1<<0)|(1<<32)
assert apply(transpose(M,N),null)==0 and rank(M)==32 and all(M)
basecols=[1<<j for j in range(W)]+[(1<<0)|(1<<2)|(1<<3)]
basecols[0]=(1<<2)|(1<<3)
assert len(set(basecols))==N
rng=Random(163)
forced=negative=checked_image=0
for trial in range(65):
    R=[1<<i for i in range(W)]
    if trial:
        for _ in range(100):
            i,j=rng.sample(range(W),2);R[i]^=R[j]
    cols=[apply(R,c) for c in basecols]; X=transpose(cols,W)
    omega=mul(mul(X,M),cols)
    if not trial:assert omega==[1<<peer(i) for i in range(W)]
    inv=inverse(omega)
    P=mul(mul(mul(M,cols),inv),X)
    assert mul(P,M)==M
    checked_image+=N
    for i,row in enumerate(M):
        if row.bit_count()!=1:continue
        j=row.bit_length()-1
        pair=parity(cols[j]&apply(inv,cols[i]))
        if not ((null>>i)&1):
            assert pair; forced+=1
        elif not pair:negative+=1
    assert not parity(cols[16]&apply(inv,cols[0]))
result={'active_vertices':N,'adjacency_rank':rank(M),'basis_changes':64,'all_direction_columns_distinct':True,
        'identity_columns_checked':checked_image,'forced_leaf_pairings_checked':forced,
        'out_of_image_leaf_failures_observed':negative,'seconds':perf_counter()-started}
(root:=Path(__file__).resolve().parent/'model_test.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
