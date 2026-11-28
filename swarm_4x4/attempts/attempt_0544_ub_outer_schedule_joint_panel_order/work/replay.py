import ast
import re
import sys
from pathlib import Path
from cut_path import solve

pattern=re.compile(r'^CASE (\S+) (\[.*?\]) (\(.*?\)) \(.*?\) (\{.*?\}) (.*)$')
name=sys.argv[1]
node_argument=sys.argv[2]
duration=float(sys.argv[3])
cap=int(sys.argv[4])
for row in Path(name).read_text().splitlines():
    if row.startswith('CASE '):
        match=pattern.fullmatch(row)
        label,r,ab,bounds,precedence = match.groups()
    if not row.startswith('UNKNOWN'):
        continue
    r,ab,bounds,precedence = map(ast.literal_eval,(r,ab,bounds,precedence))
    node = ab[0] if node_argument=="target" else int(node_argument)
    lo,hi=bounds[node]
    for i in range(lo,hi+1):
        tight = {**bounds,node:(i,i)}
        solve(f'replay-{label}-{cap}-{node}-{i}',r,ab,tight,cap,duration,precedence,3)
