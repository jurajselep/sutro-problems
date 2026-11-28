"""Enumerate inverse-zero triples and certify each possible small exceptional character set."""
from collections import Counter
from itertools import combinations, product
from functools import reduce
from operator import xor
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
I=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
def char(f,t):return (f&t).bit_count()%2==1
def triplemask(r):return sum(1<<x for x in r)
triples=[[(0,0,0)]*4]+[[r for r in combinations(range(1,16),3) if all(char(f,t) for f in r) and reduce(xor,[I[f] for f in r])==0] for t in range(1,16)]
valid=lambda B,t: all(B & triplemask(r) for r in triples[t])
def rank(ts):
    acc={0}
    for t in ts:acc|={x^t for x in acc}
    return len(acc).bit_length()-1
def badmask(t):return reduce(int.__or__,(1<<x for x in t),0)
def row(a,b,c):return badmask([a,b,c,a^b^c])
keys=sorted({row(a,b,c) for a,b,c in product(range(16),repeat=3)})
# Divide the 16-bit key into bytes. Each bucket is tiny and has its own
# 8-bit secondary table, allowing direct indexing without a giant numeral array.
hi=sorted({x>>8 for x in keys})
buckets={}
for high in hi:
    lows=[x&255 for x in keys if x>>8==high]
    mod=next(k for k in range(len(lows),257) if len({x%k for x in lows})==len(lows))
    slots=[0]*mod
    for n in keys:
        if n>>8==high:slots[(n&255)%mod]=keys.index(n)
    buckets[high]=[mod]+slots
outer=[buckets.get(k,[1,0]) for k in range(256)]
rows=[]
for i,B in enumerate(keys):
    ts=[t for t in range(1,16) if valid(B,t)]
    e=next(f for f in range(1,16) if not any(char(f,t) for t in ts))
    choices=[next((k for k,r in enumerate(triples[t]) if not B&triplemask(r)),0) for t in range(16)]
    rows.append([B,e,sum(v<<(2*j) for j,v in enumerate(choices))])
def table(name,rows):
    return 'private def '+name+' : Array (Array Nat) := #[\n'+',\n'.join('  #['+', '.join(map(str,r))+']' for r in rows)+']\n'
def pack(vals,width):return hex(sum(x<<(i*width) for i,x in enumerate(vals)))
trdata=[sum(f<<(4*j) for j,f in enumerate(r)) for tr in triples for r in tr]
out=f"private abbrev orbitCount := {len(rows)}\nprivate def tripleBits : Nat := {pack(trdata,12)}\n"
for j,(name,width) in enumerate([('badMasks',16),('escapeChars',4),('choiceBits',32)]):
    out+=f'private def {name} : Nat := {pack([r[j] for r in rows],width)}\n'
groups=[[keys.index(row(a,b,c)) for b,c in product(range(16),repeat=2)] for a in range(16)]
out+='private def indices : Array Nat := #[\n'+',\n'.join('  '+pack(group,9) for group in groups)+']\n'
(ROOT/'surplus_tables.txt').write_text(out)
counts=Counter((rank([t for t in range(1,16) if valid(badmask(B),t)]),sum(bool(valid(badmask(B),t)) for t in range(1,16))) for B in combinations(range(1,16),4) if reduce(xor,B)==0)
summary={'triples':triples[1:], 'zero_xor_four_sets':{str(k):v for k,v in counts.items()}, 'certified_padded_orbits':len(rows),'byteslots':sum(map(len,outer))}
(ROOT/'surplus_replay.json').write_text(json.dumps(summary,indent=2)+'\n')
print(summary['zero_xor_four_sets'],len(rows),mod)
