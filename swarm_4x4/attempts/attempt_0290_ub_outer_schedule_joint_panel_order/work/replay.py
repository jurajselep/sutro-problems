"""Replay a retained schedule with unrestricted fixed-trace allocation."""
import argparse
from separator import *

ap = argparse.ArgumentParser()
ap.add_argument('witness',type=Path)
ap.add_argument('output',type=Path)
args=ap.parse_args()
trial=json.loads(args.witness.read_text())
order=tuple(trial['order'])
pos={i:j for j,i in enumerate(order)}
assert sorted(order)==list(identity)
assert all(pos[d]<pos[i] for i in identity for d in pred[i])
p,q=trial['target']
assert pos[q]-pos[p]==trial['span'] < q-p
score,ir=allocate(order,wide=True,limit=5)
assert score==trial['score']
args.output.write_text(ir)
print('score',score,'target',tags[ops[p].dest],'span',q-p,'->',pos[q]-pos[p])
print('moved',[(g,pos[g]) for g in trial['region']])
print('cut',trial['crossing'])
print('separator',[(v,tags[v]) for v in trial['separator']])
region=set(trial['region'])
visited={next(iter(region))}
while True:
    adjacent=set().union(*(pred[i]|succ[i] for i in visited))&region
    expanded=visited|adjacent
    if expanded==visited:
        break
    visited=expanded
assert visited==region
assert [g for g in order if g not in region]==[g for g in identity if g not in region]
frontier=boundary(region)|{ops[i].dest for i in region}
cut=trial['crossing']
live=[v for v in sorted(frontier)
      if (pos[producer[v]] if v in producer else -1)<cut
      and (v in base.outputs or any(pos[u]>=cut for u in uses[v]))]
print('all live region values',[(v,tags[v]) for v in live])
