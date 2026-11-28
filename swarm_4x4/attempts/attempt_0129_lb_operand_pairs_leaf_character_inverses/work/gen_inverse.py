from itertools import combinations
from pathlib import Path
def mul(a,b):
    s=0
    for _ in range(4):
        if b&1: s^=a
        a=(a<<1)^ (19 if a&8 else 0); b>>=1
    return s
inv=[0]+[next(j for j in range(1,16) if mul(i,j)==1) for i in range(1,16)]
def bit(f,i,j,trans):
    if i>=16 and j<16: return bit(f,j,i,trans)
    if i>=16 or j<16 or i%4!=(j-16)//4: return 0
    a,b=i//4,(j-16)%4
    if trans:a,b=b,a
    return (mul(f,1<<b)>>a)&1
def table(name, rows):
    return 'private def '+name+' : Array (Array Nat) := #[\n'+',\n'.join('  #['+', '.join(map(str,r))+']' for r in rows)+']\n'
forms=[[sum(bit(f,i,j,False)<<j for j in range(32)) for i in range(32)] for f in range(16)]
invcols=[[sum(bit(inv[f],i,j,True)<<i for i in range(32)) for j in range(32)] for f in range(16)]
triples=[(0,0,0)]+[next((a,b,c) for a,b,c in combinations(range(1,16),3) if all((x&t).bit_count()%2 for x in (a,b,c)) and inv[a]^inv[b]^inv[c]==0) for t in range(1,16)]
Path('work/inverse_tables.txt').write_text(table('formRows',forms)+table('inverseCols',invcols)+table('inverseTriples',triples))
