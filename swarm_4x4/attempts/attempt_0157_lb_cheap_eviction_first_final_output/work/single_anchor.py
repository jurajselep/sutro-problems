from itertools import combinations_with_replacement
from ordered_probe import pairs
from probe import DIM,need

variants=[(a,b,after) for a,b in pairs for after in (False,True)]
def solve(q,target):
    universe=set(combinations_with_replacement(range(33),q))
    options={}
    for a,b,after in variants:
        ca=2*a-1
        cb=2*b-1+after
        wins=set()
        for reads in universe:
            n=b-a+1 if after or cb not in reads else b-a
            qm=sum(ca<=r<cb for r in reads)
            qe=sum(cb<=r for r in reads)
            if max(0,DIM[a]-4)+need(n,qm)+need(16-b+int(not after),qe)>=target:
                wins.add(reads)
        options[a,b,after]=wins
    print('uncovered',len(universe-set.union(*options.values())))
    while universe:
        winner=max(options,key=lambda k:len(options[k]&universe))
        covered=options[winner]&universe
        if not covered: break
        universe-=covered
        print(winner,len(covered),len(universe))

all_variants=variants
for a in range(1,12):
    variants=[v for v in all_variants if v[0]==a]
    print('anchor',a,flush=True)
    solve(3,36)
