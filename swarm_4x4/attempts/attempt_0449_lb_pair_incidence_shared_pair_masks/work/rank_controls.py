"""Replay archived graphs and perturb them into the new count tuple."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

from probe import bit, F, INV

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
TRIPLES = [q for q in combinations(F, 3) if INV[q[0]] ^ INV[q[1]] ^ INV[q[2]] == 0]


def archive(number, filename):
    path = next(ATTEMPTS.glob(f"attempt_{number}_*/work/{filename}"))
    edges = json.loads(path.read_text())["edges"]
    return [[u,v,t] for t,u,v in edges] if number=="0149" else edges


def image(edges, f, n):
    cols = [0] * n
    for u, v, t in edges:
        if bit(f, t):
            cols[u] ^= 1 << v
            cols[v] ^= 1 << u
    pivots = {}
    for col in cols:
        while col:
            i = col.bit_length() - 1
            if i not in pivots:
                pivots[i] = col
                break
            col ^= pivots[i]
    return pivots


def in_image(col, pivots):
    while col:
        row = pivots.get(col.bit_length() - 1)
        if row is None:
            return False
        col ^= row
    return True


def audit(edges, label):
    n = 1 + max(max(u, v) for u, v, _ in edges)
    stars = [[] for _ in range(n)]
    for u, v, t in edges:
        stars[u].append(t)
        stars[v].append(t)
    assert all(stars)
    bases = {f: image(edges, f, n) for f in F}
    ranks = [len(bases[f]) for f in F]
    leaves = [u for u, ts in enumerate(stars) if len(ts) == 1 and ts[0]]
    representatives = [(u if u in leaves else v, t) for u,v,t in edges if u in leaves or v in leaves]
    misses = {f: [u for u in leaves if bit(f, stars[u][0]) and not in_image(1 << u, bases[f])]
              for f in F}
    violations = []
    for q in TRIPLES:
        good = [u for u, t in representatives if all(bit(f,t) and u not in misses[f] for f in q)]
        cap = sum((len(bases[f])-32)//2 for f in q)
        if len(good)>cap:
            violations.append(dict(characters=q, representatives=good, surplus=cap))
    return dict(name=label, products=len(edges), directions=n,
                frequent=sum(len(ts)>=4 for ts in stars), ranks=ranks,
                edge_tags=dict(sorted(Counter(t for _,_,t in edges).items())),
                stars={str(k):c for k,c in sorted(Counter(tuple(sorted(s)) for s in stars).items())},
                edges=edges, leaves=leaves, missing_coordinates=misses,
                violated_common_image_triples=violations)


def search(rng, base, tries):
    degrees = Counter(w for u,v,t in base for w in (u,v))
    leaves = [u for u,d in degrees.items() if d==1]
    doubles = [u for u,d in degrees.items() if d==2]
    for attempt in range(1, tries+1):
        a,b,c,d = rng.sample(doubles,4)
        trans = {b:a, d:c}
        kept = {u:i for i,u in enumerate(sorted(degrees.keys()-trans.keys()))}
        physical = {u:kept[trans.get(u,u)] for u in degrees}
        x,y,z,w = rng.sample(leaves,4)
        edges = [(min(physical[u],physical[v]),max(physical[u],physical[v]),t)
                 for u,v,t in base+[[x,y,rng.randrange(1,16)],[z,w,rng.randrange(1,16)]]]
        if any(u==v for u,v,t in edges):
            continue
        if all(len(image(edges,f,len(kept)))>=32 for f in F):
            return attempt, edges
    return tries, None


def main():
    controls = [audit(archive("0149", "matched_barrier.json"), "attempt 149"),
                audit(archive("0153", "matched.json"), "attempt 153")]
    base = archive("0390", "rewired_counterexample.json")
    tried, edges = search(Random(449),base,40000)
    if edges:
        controls.append(audit(edges, "seed 449 rank-only rewire"))
        assert (controls[-1]["products"],controls[-1]["directions"],controls[-1]["frequent"])==(40,44,2)
    assert all(control["violated_common_image_triples"] for control in controls)
    (WORK/"counterexamples.json").write_text(json.dumps(controls,indent=2)+"\n")
    print("perturbations", tried, "found target tuple", edges is not None)
    for control in controls:
        print(control["name"], Counter(control["ranks"]), len(control["violated_common_image_triples"]))


if __name__ == "__main__":
    main()
