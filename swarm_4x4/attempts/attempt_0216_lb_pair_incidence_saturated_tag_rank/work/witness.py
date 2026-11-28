"""Construct a small cover of all non-outer-product tags by annihilating left pencils."""
from pathlib import Path
import json
from itertools import accumulate
from operator import xor
w=Path(__file__).resolve().parent;dest=w.parent/'candidate/lean/Matmul4x4/Proofs'
def mul(a,b):
    out=0
    for i in range(4):
        for k in range(4):
            if a & 1<<(4*i+k):out^=((b>>(4*k))&15)<<(4*i)
    return out
def invert(a):
    rows=[(a>>(4*i)&15)|(16<<i) for i in range(4)]
    for i in range(4):
        k=next((j for j in range(i,4) if rows[j]&(1<<i)),None)
        if k is None:return None
        rows[i],rows[k]=rows[k],rows[i]
        for j in range(4):
            if j!=i and rows[j]&(1<<i):rows[j]^=rows[i]
    return sum((r>>4)<<(4*i) for i,r in enumerate(rows))
G=[i for i in range(65536) if invert(i) is not None]
id=0x8421;x=8|9<<4|2<<8|4<<12
basis=[id,x,mul(x,x),mul(x,mul(x,x))]
field=[next(reversed(list(accumulate([v for i,v in enumerate(basis) if w&(1<<i)],xor,initial=0)))) for w in range(16)]
seen=set();cosets=[]
for s in G:
    if s not in seen:
        cosets.append(s);seen.update(mul(s,f) for f in field[1:])
assert len(cosets)==1344
full=(1<<65536)-1
unit=[(full//((1<<(2<<k))-1)*((1<<(1<<k))-1))<<(1<<k) for k in range(16)]
def hit_mask(matrix):
    bits=0
    for k in range(16):
        if matrix&(1<<k):bits^=unit[k]
    return bits
reps=[tuple(mul(s,v) for v in basis) for s in cosets]
sets=[full ^ (hit_mask(a)|hit_mask(b)|hit_mask(c)|hit_mask(d)) for a,b,c,d in reps]
outer={sum((b if a>>i&1 else 0)<<(4*i) for i in range(4)) for a in range(1,16) for b in range(1,16)}
rem=full^(1+sum(1<<i for i in outer));pick=[];cert=bytearray(65536)
while rem:
    i=max(range(len(sets)),key=lambda i:(sets[i]&rem).bit_count())
    add=sets[i]&rem;assert add
    rem^=add;pick.append(i)
    arr=add.to_bytes(8192,'little')
    for j,val in enumerate(arr):
        while val:
            bit=val&-val
            cert[8*j+bit.bit_length()-1]=len(pick)
            val^=bit
payload=[(*reps[i],invert(cosets[i])) for i in pick]
(w/'witness.json').write_text(json.dumps(payload)+'\n')
print(len(outer),'rank-one masks;',len(pick),'left pencils cover all',65536-len(outer)-1,'remaining nonzero masks.')
header='namespace Matmul4x4.Proofs.SaturatedTagData\n'
table='''abbrev W := Fin 65536
structure Pencil where
  s : Nat
  x : Nat
  y : Nat
  z : Nat
  inv : Nat
deriving Inhabited, DecidableEq
def catalogue : Array Pencil := #[\n'''+',\n'.join('  ⟨'+','.join(map(str,r))+'⟩' for r in payload)+']\n'
chunks=[int.from_bytes(cert[i:i+32],'little') for i in range(0,len(cert),32)]
table+='private def words : Array Nat := #[\n'+',\n'.join('  '+str(x) for x in chunks)+']\n'
table+='''def witness (t : Nat) := ((words[t/32]?.getD 0) >>> (8*(t%32))) % 256
end Matmul4x4.Proofs.SaturatedTagData
'''
(dest/'SaturatedTagData.lean').write_text(header+table)
