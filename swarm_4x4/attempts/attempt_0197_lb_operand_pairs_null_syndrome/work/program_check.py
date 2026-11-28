"""Use the official exact integer scorer and preserve the physical product endpoints."""
from pathlib import Path
from random import Random
from collections import Counter
import json, sys, time
W=Path(__file__).resolve().parent
src=next(W.parents[1].glob('attempt_0187*/work/replay.py'))
namespace={'__file__':str(src)}
exec(compile(src.read_text().split('rng=Random(187)')[0],str(src),'exec'),namespace)
generate,score,inv,ratio,bit=[namespace[k] for k in ['generate','score_4x4','inv','inverse_pair','dot']]
start=time.monotonic()
cache={}
def functional(a,b):
    key=(a,b)
    if key not in cache:cache[key]=sum(ratio(a,b,fg)<<k for k,fg in enumerate((1,9,13,15)))
    return cache[key]
def test(splits):
    ir,rows=generate(splits); assert score(ir)>0
    tensor=0; signed=[]
    for a,b,t in rows:
        l=functional(a,b)
        tensor ^= sum(t<<4*k for k in range(4) if l>>k&1)
        signed.append((a,b,t,l))
    assert tensor==0
    a,b,t,l=signed[0]
    assert t!=0 and (tensor^t)!=0 # toggle one product's low functional bit
    sat=near=seen=misses=tighter=0
    for f in range(1,16):
        edges=[(a,b,l) for a,b,t,l in signed if bit(f,t)]
        d=Counter(v for a,b,_ in edges for v in (a,b)); actual=Counter()
        for a,b,l in edges:
            if bit(inv[f],l): actual[a]+=1;actual[b]+=1
        if len(d)==32:
            sat+=1;seen+=len(d);assert all(actual[x]%2==1 for x in d)
        if len(d)==33:
            near+=1;failed=sum(v==1 and actual[x]==0 for x,v in d.items())
            misses+=failed
            assert 16+failed<=len(edges)
            tighter+=len(edges)-16 < 2+sum(max(0,v-2) for v in d.values())
    return [sat,near,seen,misses,tighter]
rng=Random(197)
coords=[(i,j,k) for i in range(4) for j in range(4) for k in range(4)]
cases=[{}, {(0,0,0):1}]
for _ in range(128):
    cases.append({(i,j,k):rng.choice([w for w in range(16) if w!=4*i+k])
                  for i,j,k in rng.sample(coords,rng.randrange(1,8))})
stats=[test(c) for c in cases]
keys="saturated_characters near_characters physical_star_parity_checks actual_failed_selected_leaves near_caps_stricter_than_branch".split()
print(json.dumps(dict(valid_integer_programs=len(cases),rejected_single_bit_mutations=len(cases),**dict(zip(keys,map(sum,zip(*stats)))),elapsed_ms=int(1000*(time.monotonic()-start))),indent=2))
