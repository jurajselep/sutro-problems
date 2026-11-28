from itertools import combinations
from collections import Counter
INV = [0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
chars = range(1,16)
def hit(a,b): return (a&b).bit_count()%2
def fs(t,l): return frozenset(f for f in chars if hit(t,f) and not hit(l,INV[f]))
pair = {pair:t for t in chars for l in range(16) if len(pair:=fs(t,l))==2}
counts=Counter()
survive=[]
for m in chars:
 for near in combinations([f for f in chars if f!=m],4):
    choices = [(f,pair[frozenset((f,m))]) for f in near if frozenset((f,m)) in pair]
    caps = {t:(60+4*(2*hit(t,m)-1)+2*sum(2*hit(t,f)-1 for f in near))//8 for _,t in choices}
    if sum(caps.values())<18:
        counts['tag Fourier']+=1
        continue
    # Each of two degree-four stars has exactly one all-selected character.
    if sum(min(4,caps[t]) for f,t in choices)+2<18:
        counts['per-near branch']+=1
        continue
    survive.append((m,near,choices,caps))
print(counts,'surviving',len(survive))
print(survive[:5])
for m,near,choices,caps in survive:
    span = {0}
    for f in near: span |= {f^a for a in span}
    print(m,near,len(span),m in span, [sum(hit(t,f) for f in near) for t in caps])
m,ns,chs,caps=survive[0]
for t in caps:
 print(t,[f for f in chars if hit(t,f)])
print('major eligibility',[(f,pair[frozenset((f,m))]) for f in chars if frozenset((f,m)) in pair])
