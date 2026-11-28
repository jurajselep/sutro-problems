from collections import Counter
from pathlib import Path
from time import perf_counter
root=Path(__file__).parent

def groups(row):
    c,n,n1,_,m,_,_,p,_,_,r9,_,_,d=row
    h=max(120+c+(c+3)//4,121 if p<40 else 120)
    if p<=38 or 4*p<152+3*c+(c+3)//4:
        h=max(h,122+c+c//4)
    return range(h-2*p,min((n+4+m+32+2*d)//2,4+m+n1+d,
                          (n+r9+c-22+32+2*d)//2,r9+c-22+n1+d)+1)

def singleton_bound(p,D):
    return max(f for f in range(33)
               if 480+5*f<=4*D+8*p and
               (p>38 and 4*p>=152+3*f+(f+3)//4 or 485+5*f<=4*D+8*p))

def main():
    t=perf_counter()
    counts=Counter()
    survivors=[]
    rows=[tuple(map(int,line.split())) for line in (root/'rows450.txt').read_text().splitlines()]
    for row in rows:
        c,n,n1,n4,m,q,t0,p,q1,e,r9,r16,r25,d=row
        supply=4+n+m+d
        for D in groups(row):
            counts['assignments']+=1
            if 1920+22*D+(10 if p<=38 else 0)>30*supply+26*p:
                continue
            counts['accepted-budget']+=1
            fmax=singleton_bound(p,D)
            K=max(0,D+32-supply)
            if 6*K-2*min(fmax,K)>2*p:
                continue
            counts['integer-components']+=1
            # Pure or mixed ADD/SUB reads needed for partition merges, with same mix as arrival cover.
            if not any(32+2*D+mix<=fmax+2*(4+m+n+min(d,(1<<mix)-1))
                       for mix in range(n+1)):
                continue
            counts['arrival-neighborhood']+=1
            survivors.append((*row,D,K,fmax))
    (root/'survivors.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in survivors))
    print(len(rows),counts,perf_counter()-t)
    print(Counter(s[7] for s in survivors))
if __name__=='__main__':
    main()
