from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import json
work=Path(__file__).resolve().parent
F=range(1,16); I=(0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
def v(f,t):return (f&t).bit_count()%2
def mask(f):return sum(int(f(i))<<i for i in F)
V={t:mask(lambda f:v(f,t)) for t in F}
Q={(t,l):mask(lambda f:v(f,t)*v(l,I[f])) for t in F for l in range(16)}
H=1738;ordinary=65534^H
leaf=[a for a,b in Q.items() if not (V[a[0]]^b)&ordinary]
good={t for t,l in leaf}
pairs=[]
for a,b in combinations(Q,2):
    t,u=a[0],b[0]
    if t==u:continue
    if not (V[t]|V[u])&ordinary ^ ((Q[a]^Q[b])&ordinary):
        pairs.append((a,b))
lines={tuple(sorted([a[0],b[0],a[0]^b[0]])) for a,b in pairs}
W={t:(2*sum(2*(32+2*(H>>f&1)) for f in F if v(f,t))-sum(2*(32+2*(H>>f&1)) for f in F))//8 for t in F}
if __name__=='__main__':
    print('leaf',leaf,'pairs',len(pairs),'lines',len(lines),'W',W)
    print('bad-point counts',Counter(len(set(z)-good) for z in lines))
    print('lines with 3 bad',sorted(z for z in lines if len(set(z)-good)==3))
    print('lines with 2 bad',sorted(z for z in lines if len(set(z)-good)==2))
