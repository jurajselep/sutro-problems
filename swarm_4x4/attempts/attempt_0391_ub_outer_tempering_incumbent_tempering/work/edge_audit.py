"""Verify arithmetic-order keys and replay archived plateau edges."""
from collections import Counter
from pathlib import Path
import subprocess
import sys

from refine import open_text, records, Parent

NAME = sys.argv[1]
prefix = Path(NAME)
trace = {}
orders = {}
ir_by_id = {}
max_depth = 0
depth = {0: 0}
for hdr, ir in records(prefix.with_suffix('.irs')):
    idx, vertex, cost = map(int, hdr.split())
    p = Parent(ir)
    key = p.order
    if key in orders:
        assert orders[key] == vertex
    else:
        orders[key] = vertex
    trace[idx] = tuple(p.tags[op.dest] for op in p.ops)
    if prefix.name in {'transfer','alternate'}:
        ir_by_id[idx] = ir
assert len(set(orders.values())) == len(orders)
counts=Counter()
with open_text(prefix.with_suffix('.tsv')) as stream:
    rows = stream.readlines()
for line in rows:
    a, b, move, *how = line.split('\t')
    a,b=int(a),int(b)
    if b not in depth:
        depth[b] = depth[a]+1
    max_depth=max(max_depth,depth[b])
    if move=='transfer':
        src=prefix.with_suffix('.replay-parent.ir')
        dst=prefix.with_suffix('.replay-child.ir')
        src.write_text(ir_by_id[a])
        subprocess.run(['work/transfer','replay',str(src),*how,str(dst)],check=True)
        assert dst.read_text().strip() == ir_by_id[b].strip()
    else:
        _, perm = how
        perm = list(map(int,perm.split(',')))
        assert sorted(perm) == list(range(len(trace[a])))
        assert tuple(trace[a][i] for i in perm) == trace[b],(a,b,move)
    counts[move]+=1
assert set(trace) == set(depth)
print('replayed',dict(counts),'maximum recorded discovery depth',max_depth,'vertices',len(orders))
