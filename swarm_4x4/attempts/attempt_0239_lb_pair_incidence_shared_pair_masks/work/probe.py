import json
from itertools import combinations
from pathlib import Path
from collections import Counter
w=Path(__file__).resolve().parent
inv=json.loads(next(w.parents[1].glob('attempt_0167*/work/replay.json')).read_text())['inverse']
F=range(1,16)
s=[sum(1<<f for f in F if (f&t).bit_count()%2) for t in range(16)]
ok=[sum(1<<f for f in F if (l&inv[f]).bit_count()%2) for l in range(16)]
fail=[{a&~b for b in ok} for a in s]
pairs={a|b for a in s for b in s}
bc=int.bit_count
summary=Counter()
for H in combinations(F,4):
    h=sum(1<<f for f in H)
    T=[t for t in F if any(x&~h==0 for x in fail[t])]
    A=[f for f in F if all(not (s[t]>>f&1) for t in T)]
    if not A: continue
    summary[len(A),len(set(H)&set(A))]+=1
print('annihilator size, overlap with major:', sorted(summary.items()))
for D,Bmin in [(51,0),(52,2)]:
    P=36
    c=int(D==52)
    for B in range(Bmin,5):
        N=2*P-D-B
        U=4*D+8*P-488-2*B-c
        if U>=0:
            print(D,B,N,U,(2+B)*U,'one-point passes:',N+(2+B)*U>=32)

def screen(P,D,c):
    masks=[]
    for H in range((4*D+8*P-480-5*c)//2+1):
        for hs in combinations(F,H):
            h=sum(1<<f for f in hs)
            T=[t for t in F if any(x&~h==0 for x in fail[t])]
            A=sum(1<<f for f in F if all(not (s[t]>>f&1) for t in T))
            q=sum(1<<f for f in F if sum(s[t]>>f&1 for t in T)==2) & ~h
            cap=max(bc(q&x) for x in pairs)
            leaf=max(bc(q&s[t])-min(bc(q&x) for x in fail[t]) for t in range(16))
            masks.append((H,h,A,q,cap,leaf))
    out=Counter()
    for H,h,A,q,pc,lc in masks:
        for B in range(2*c,10):
            N=2*P-D-B
            for U in range(4*D+8*P-480-2*H-2*B-c+1):
                spare=4*D+8*P-480-2*H-2*B-c-U
                fail_cap=(2+B)*U-(c*max(0,U-1) if spare==0 else 0)
                if (2-H)*(D-N-spare//8)>fail_cap: continue
                if bc(A)*(32-N)>max(bc(A&t) for t in s)*fail_cap: continue
                if 32*bc(q)>lc*(D-N)+pc*N+(bc(q)-pc)*B+(2+B)*min(U,bc(q)): continue
                out[H,B,U,bc(A),bc(q)]+=1
    return out
for P,D,c in [(36,51,0),(36,52,1),(37,48,0),(38,46,0)]:
    print(P,D,c,sorted(screen(P,D,c).items()))
hist=Counter()
for H in combinations(F,3):
    h=sum(1<<f for f in H)
    T=[t for t in F if any(x&~h==0 for x in fail[t])]
    A=[f for f in F if all(not (s[t]>>f&1) for t in T)]
    qs=[q for q in [27388,55154,48526] if q&h==0]
    hist[len(A),bool(qs)]+=1
print('three-major census:', sorted(hist.items()))
