"""Enumerate the physical label catalogue and compare to the exact LRAT row input."""
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys
from time import perf_counter

start = perf_counter()
attempts = Path(__file__).resolve().parents[2]
source = next(attempts.glob('attempt_0639_*/work'))
sys.path.insert(0, str(source))
from encode import inventory, model

H = 1738
inverse = (0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
nonzero = range(1,16)
ordinary = [f for f in nonzero if not (H >> f & 1)]
labels = [(t,a) for t in nonzero for a in range(16)]
def visible(f, a):
    return (f & a[0]).bit_count() % 2
def match(f, a):
    return visible(f, a) * ((inverse[f] & a[1]).bit_count() % 2)
singles = [a for a in labels if all(match(f,a) == visible(f,a) for f in ordinary)]
pairs = [(a,b) for a,b in combinations(labels,2)
         if a[0] < b[0] and all(match(f,a) ^ match(f,b) == visible(f,a) | visible(f,b)
                               for f in ordinary)]
edges = sorted(set(singles).union(a for pair in pairs for a in pair))
W = {t: 5 + sum((H >> f & 1) * visible(f,(t,0)) for f in nonzero) for t in nonzero}
coordinates = {}
bounds = []
def variable(kind, key, upper):
    j = len(bounds)
    coordinates[kind,key] = j
    bounds.append([0,upper])
    return j
L = {a: variable('L',a,W[a[0]]//2) for a in singles}
E = {a: variable('E',a,W[a[0]]//2) for a in edges}
def line(p):
    a,b = p[0][0],p[1][0]
    return tuple(sorted((a,b,a^b)))
Y = {p: variable('Y',p,min(W[t] for t in line(p))) for p in pairs}
members = defaultdict(list)
for p in pairs:
    members[line(p)].append(p)
N = {l: variable('N',l,min(W[t] for t in l)) for l in members}

rows = []
families = []
def row(family,target,terms):
    terms = dict(terms)
    rows.append((target,target,terms))
    families.append(family)
row('leaf_total',30,((j,1) for j in L.values()))
row('pair_total',21,((j,1) for j in Y.values()))
row('edge_total',36,((j,1) for j in E.values()))
for l,j in N.items():
    row('line_count',0,[(j,1),*((Y[p],-1) for p in members[l])])
for a,j in E.items():
    row('stub',0,[(j,2),*((Y[p],-1) for p in pairs if a in p),*([(L[a],-1)] if a in L else [])])
for t in nonzero:
    leaf = [(j,1) for a,j in L.items() if a[0]==t]
    row('point_line',W[t],[(j,2) for j,_ in leaf]+[(j,1) for l,j in N.items() if t in l])
    row('point_edge',W[t],[(j,2) for a,j in E.items() if a[0]==t]+leaf+
        [(j,1) for p,j in Y.items() if p[0][0]^p[1][0]==t])

case = [36,51,0,H,0,0,30,21,[]]
archived_rows, archived_bounds, roles = model(case,inventory(case),False)
chosen = json.loads((source/'reduced-rows.json').read_text())
assert len(chosen) == len(set(chosen)) == 163
assert max(chosen) < len(rows)
assert roles == {'L':list(L.values()),'N':list(N.values()),'E':list(E.values()),'Y':list(Y.values())}
assert archived_bounds[:len(bounds)] == bounds
for i in chosen:
    lo,hi,coefs = rows[i]
    old_lo,old_hi,old_coefs = archived_rows[i]
    assert (lo,hi,coefs) == (old_lo,old_hi,old_coefs) or (-hi,-lo,{j:-a for j,a in coefs.items()}) == (old_lo,old_hi,old_coefs), i
assert all(families[i] != 'edge_total' for i in chosen)
from ast import literal_eval
log = Path(__file__).with_name('catalogue-values.log')
if log.exists():
    actual = [literal_eval(line) for line in log.read_text().replace(',\n',',').splitlines()]
    assert actual == [[list(a) for a in singles],
                      [list(a+b) for a,b in pairs],
                      [list(a) for a in edges],
                      [sum(1 << t for t in l) for l in N]]
record = dict(singles=len(L), pairs=len(Y), lines=len(N), edges=len(E), structural_box_coordinates=len(bounds),
              checked_rows=len(chosen), elapsed_seconds=perf_counter()-start,
              rows_by_family={f:sum(families[i]==f for i in chosen) for f in sorted(set(families))})
Path(__file__).with_name('row-audit.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
