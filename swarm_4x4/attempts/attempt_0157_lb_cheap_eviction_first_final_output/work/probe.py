from itertools import combinations
from collections import Counter
from subprocess import check_output
from pathlib import Path

DIM = (0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32)

def need(n, q, size=4):
    return min(max(0, DIM[n-e]+e-size-q) for e in range(min(n,size+q)+1))

def fixed(a,b,q,size=4):
    return min(max(0,DIM[a]-size)+need(b-a,u,size)+need(16-b,v,size)
               for u in range(q+1) for v in range(q-u+1))

if __name__ == '__main__':
    launcher = Path(__file__).resolve().parents[3] / 'scripts/extremal-scan'
    binary = check_output([launcher,'--print-binary','joint-reserve'],text=True).strip()
    for size in (4,9,16,25):
        for q in range(6):
            options = sorted((fixed(a,b,q,size),a,b) for a,b in combinations(range(1,16),2))
            print(size,q,options[-5:])
    rows = [tuple(map(int,line.split())) for line in check_output(
        [binary,'joint-reserve','cases','444','--rounded-covers'],text=True).splitlines()]
    print('frontier',len(rows),Counter((r[5],r[3]+r[4]) for r in rows))
    for q in sorted({r[5] for r in rows}):
        floor=max(fixed(a,b,q) for a,b in combinations(range(1,16),2))
        print('cut',q,floor,'exclusions',sum(r[5]==q and r[3]+r[4]<floor for r in rows))
