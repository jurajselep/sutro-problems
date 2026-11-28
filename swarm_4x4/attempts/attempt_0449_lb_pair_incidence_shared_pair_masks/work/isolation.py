from collections import Counter
from itertools import combinations
from probe import bit, F, INV
T=[q for q in combinations(F,3) if INV[q[0]]^INV[q[1]]^INV[q[2]]==0]
L={t:[q for q in T if all(bit(f,t) for f in q)] for t in F}
for k in (1,2,3):
    hists=Counter()
    for H in combinations(F,k):
        opts=[t for t in F if all(set(q).intersection(H) for q in L[t])]
        hists[len(opts)]+=1
    print(k,hists)
