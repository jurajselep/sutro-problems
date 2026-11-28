"""Seeded check of raw component accounting with cancellations and zero tags."""
from collections import Counter
from random import Random

from probe import bit, F
from rank_controls import image, in_image


def check(edges, n):
    degree = Counter(w for u, v, _ in edges for w in (u,v))
    for f in F:
        slots = [(u,v,t) for u,v,t in edges if bit(f,t)]
        deg = Counter(w for u,v,_ in slots for w in (u,v))
        basis = image(slots,f,n)
        nullity = len(deg)-len(basis)
        remaining = set(deg)
        ucount = sum(degree[x]==1 and not in_image(1 << x,basis) for x in deg)
        branch = sum(max(0,d-2) for d in deg.values())
        singular_branch = 0
        singular_count = 0
        while remaining:
            part = {min(remaining)}
            while True:
                next_part = part | {w for u,v,_ in slots if u in part or v in part for w in (u,v)}
                if next_part == part:
                    break
                part = next_part
            remaining -= part
            selected = [e for e in slots if e[0] in part]
            local = image(selected,f,n)
            excess = sum(max(0,deg[x]-2) for x in part)
            leaves = {x for x in part if deg[x]==1}
            assert len(leaves) == 2+excess-2*(len(selected)-len(part)+1)
            if len(local)<len(part):
                singular_count += 1
                singular_branch += excess
                if ucount == 2*nullity+branch:
                    assert len(part)-len(local)==1
                    assert len(selected)+1==len(part)
                    assert all(degree[x]==1 and not in_image(1 << x,local) for x in leaves)
        assert ucount <= 2*singular_count+singular_branch <= 2*nullity+branch


rng = Random(449)
for _ in range(400):
    n = rng.randrange(2,30)
    edges = []
    for _ in range(rng.randrange(1,45)):
        u,v = rng.sample(range(n),2)
        edges.append((u,v,rng.randrange(16)))
    check(edges,n)
print("400 tagged multigraphs, all 15 selectors: component inequalities and equality implications pass.")
