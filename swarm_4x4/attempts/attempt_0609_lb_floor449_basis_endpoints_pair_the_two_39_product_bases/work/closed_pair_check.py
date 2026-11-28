"""Finite matching and proof ledger for the final leafless configuration."""
from basis import *
from collections import Counter
p=next(work.parents[1].glob('attempt_0601*/work'))
survive=[c for c,s in map(json.loads,(work/'near-survive.jsonl').read_text().splitlines())]
certs=list(map(json.loads,(work/'near-certs.jsonl').read_text().splitlines()))
def key(c):return tuple(c[:-1])+tuple(c[-1])
decisions={}
for name in ('forty','general','retry'):
    for r in map(json.loads,(work/(name+'.jsonl')).read_text().splitlines()):
        decisions[key(r['case'])]=r['status']
branch=[c for c in survive if c[-1]]
assert len(branch)==58 and set(map(key,branch))==set(decisions)
assert set(decisions.values())=={'INFEASIBLE'}
assert len(certs)==118 and len({key(c) for c,r,W,q in certs})==118
leafless=[c for c in survive if not c[-1]]
assert leafless==[[40,40,0,0,0,0,0,40,[]]]
ls,pairs=options(0,0)
assert not ls and len(pairs)==15
mate={};records=[]
for a,b,_ in pairs:
    assert a not in mate and b not in mate
    mate[a]=b;mate[b]=a
    candidates=[f for f in F if V[a[0]]&V[b[0]]&(1<<f)]
    assert len(candidates)==4
    records.append(dict(first=a,second=b,selectors=candidates))
# Any vertex fixes one of these pairs, hence both endpoints of every
# incident edge have the same unordered pair. Choose a selector that
# sees both tags. Every vertex of that class then has selected degree two.
# Multiplicity-two edges cancel in the binary adjacency, preserving even parity.
# Its nonzero class indicator is in the left kernel, contradicting saturation.
out=dict(previous=818,low_product_exclusions=8,inventory_exclusions=633,
         integer_separators=len(certs),paired_infeasible=len(decisions),matched_class=1,
         matching=records)
assert sum(out[k] for k in ('low_product_exclusions','inventory_exclusions','integer_separators','paired_infeasible','matched_class'))==out['previous']
(work/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
print('818 = 8 + 633 + 118 + 58 + 1; 30 labels, 15 disjoint pairs, 4 joint selectors per pair.')
