"""Standalone exact certificate checker. Requires only the Python standard library."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json

work = Path(__file__).resolve().parent
def read(name):
    return json.loads((work / name).read_text())

inverse = (0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
def evaluation(x, sequence):
    return sum(1 << s for s in range(1,16) if (x & sequence[s]).bit_count() & 1)

vis = [evaluation(t, range(16)) for t in range(16)]
dual = [evaluation(h, inverse) for h in range(16)]
def multiply(x, y):
    z = 0
    for i in range(4):
        if y & (1 << i):
            z ^= x << i
    for i in (6,5,4):
        if z & (1 << i):
            z ^= 19 << (i-4)
    return z

perms = set()
for scale in range(1,16):
    perm = tuple(range(16))
    for _ in range(4):
        perms.add(tuple(multiply(scale, s) for s in perm))
        perm = tuple(multiply(s,s) for s in perm)
assert len(perms) == 60
for perm in perms:
    for family in (vis,dual):
        transformed = {sum(1 << perm[s] for s in range(1,16) if mask >> s & 1) for mask in family}
        assert transformed == set(family)

@lru_cache(maxsize=200)
def local(exc):
    low = sum(1 << s for s in range(1,16) if s not in exc)
    labels = list(dict.fromkeys((v,v & h & low) for v in vis for h in dual))
    vertices = []
    for i,(v,m) in enumerate(labels):
        if v and m == (v & low):
            vertices.append((i,None,v))
    for i,j in combinations_with_replacement(range(len(labels)),2):
        a,m = labels[i]
        b,n = labels[j]
        if (m ^ n) == ((a | b) & low):
            vertices.append((i,j,a | b))
    return vertices

parities = {(tuple(r["high"]),tuple(r["near"])):int(r["witness"],16) for r in read("parity.json")}
counts = [0,0,0]
for case,(p,d,nh,nn) in zip(read("separators.json"),[(37,48,4,0),(38,46,3,1),(38,46,3,2),(38,46,4,0)],strict=True):
    assert (case["p"],case["d"]) == (p,d)
    targets = { (h,n) for h in combinations(range(1,16),nh)
                for n in combinations([s for s in range(1,16) if s not in h],nn) }
    reps = {(tuple(r["high"]),tuple(r["near"])):r["weights"] for r in case["rows"]}
    if (nh,nn)==(3,2):
        assert not reps.keys() & parities.keys()
        reps.update(parities)
    for (high,near),w in reps.items():
        assert len(high)==nh and len(near)==nn and not set(high)&set(near)
        orbit = {(tuple(sorted(f[s] for s in high)),tuple(sorted(f[s] for s in near))) for f in perms}
        assert orbit <= targets
        targets -= orbit
        counts[2] += len(orbit)
        nodes = local(tuple(sorted(high+near)))
        occupied = [34 if s in high else 33 if s in near else 32 for s in range(1,16)]
        leaves = 2*(d-p)
        if isinstance(w,list):
            assert len(w)==17 and all(type(x) is int for x in w)
            assert all(w[s+1] <= 0 for s in high)
            assert d*w[0]+leaves*w[1]+sum(x*y for x,y in zip(w[2:],occupied)) < 0
            for leaf,mask in {(j is None,v) for _,j,v in nodes}:
                assert w[0]+leaf*w[1]+sum(w[s+1] for s in range(1,16) if mask>>s&1) >= 0
            counts[0]+=1
        else:
            assert 8*leaves+12*(d-leaves)==sum(occupied)
            assert (d*(w&1)+leaves*(w>>1&1)+sum(x*(w>>(s+1)&1) for s,x in enumerate(occupied,1)))%2 == 1
            for i,j,mask in nodes:
                if mask.bit_count() != (8 if j is None else 12):
                    continue
                ones = ((w&1) + (j is None)*(w>>1&1) + (w>>(17+i)&1)
                        + sum(w>>(s+1)&1 for s in range(1,16) if mask>>s&1))
                if j is not None:
                    ones += w>>(17+j)&1
                assert ones%2 == 0
            counts[1]+=1
    assert not targets
assert counts == [627,31,38220], counts
print("Verified 627 integer inequalities and 31 binary parity contradictions, covering 38,220 assignments.")
