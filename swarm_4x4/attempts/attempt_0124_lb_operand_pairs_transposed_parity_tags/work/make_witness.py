"""Produce the small binary linear maps used by the kernel's orbit averaging."""
from pathlib import Path

# Swap 1 and b via a transvection; b fixed only for b=1.
def center(b):
    if b == 1: return list(range(1,16))
    v = b^1
    l = next(l for l in range(1,16) if (l&1).bit_count()%2 and not (l&v).bit_count()%2)
    return [x ^ (v if (x&l).bit_count()%2 else 0) for x in range(1,16)]

# GF(8) on the upper three bits, x^3+x+1=0.
def xtime(q): return ((q<<1)^ (11 if q&4 else 0)) & 7

def stabilizer(power, char):
    result=[]
    for x in range(1,16):
        q=x>>1
        for _ in range(power): q=xtime(q)
        result.append((q<<1) | ((x&1) ^ ((char&(x>>1)).bit_count()%2)))
    return result

def table(name, maps):
    rows=',\n    '.join('#['+', '.join(str(x-1) for x in m)+']' for m in maps)
    return f'private def {name} : Array (Array Nat) := #[\n    {rows}]\n'

if __name__ == '__main__':
    generated=table('centers',[center(b) for b in range(1,16)])+table('stabilizers',[stabilizer(p,c) for p in range(7) for c in range(8)])
    Path('work/witness_tables.txt').write_text(generated)
