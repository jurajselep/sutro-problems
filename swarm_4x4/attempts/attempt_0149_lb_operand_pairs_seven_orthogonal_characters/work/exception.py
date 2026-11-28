"""Construct the finite witnesses for the at-most-two-exceptional-character case."""
from itertools import combinations, product
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path
import json
from time import perf_counter
started=perf_counter()
I=(0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
def bit(f,t):return (f&t).bit_count()%2
def mask(xs):return reduce(int.__or__,(1<<x for x in xs),0)
triples=[[(0,0,0)]*4]+[[r for r in combinations(range(1,16),3)
            if all(bit(f,t) for f in r) and reduce(xor,(I[f] for f in r))==0] for t in range(1,16)]
allowhist=Counter()
for n in range(3):
    for bs in combinations(range(1,16),n):
        allowed=[t for t in range(1,16) if all(mask(bs)&mask(r) for r in triples[t])]
        allowhist[n,len(allowed)]+=1
        assert len(allowed)<=1
def pack(values,width):return sum(v<<(i*width) for i,v in enumerate(values))
only=[]; picks=[]
for a,b in product(range(16),repeat=2):
    B=mask((a,b)); allowed=[t for t in range(1,16) if all(B&mask(r) for r in triples[t])]
    only.append(allowed[0] if allowed else 1)
    picks.append(pack([next((k for k,r in enumerate(triples[t]) if not B&mask(r)),0) for t in range(16)],2))
for t in range(1,16):
    orth=[f for f in range(1,16) if not bit(f,t)]
    assert len(orth)==7
    assert max(sum(bit(a,x) or bit(a,y) for a in orth) for x,y in product(range(16),repeat=2))==6
D,c,P=43,2,40
N,T=2*P-D-2*c,(2*P-D)//2
out={'D':D,'c':c,'P':P,'upper_active_sum':4*(D+2*P)-5*c,
     'nonleaf_count_max':N,'degree_at_least_three_max':T,
     'active_upper_on_orthogonal_characters':6*N+T,'active_lower':7*32,
     'allowed_nonzero_leaf_tag_histogram':{str(k):v for k,v in sorted(allowhist.items())},'seconds':perf_counter()-started}
work=Path(__file__).resolve().parent
(work/'escape_row.json').write_text(json.dumps(out,indent=2)+'\n')
data={ 'triples': pack([pack(r,4) for rs in triples for r in rs],12), 'onlyTags':pack(only,4),'choices':pack(picks,32) }
(work/'tables.txt').write_text('\n'.join(f'private def {name} : Nat := {hex(v)}' for name,v in data.items())+'\n')
print(out)
