"""Join the frozen physical-group census to the reproducible Rust row scan."""
from hashlib import sha256
import json
from pathlib import Path
import sys

data = Path(sys.argv[1]).read_bytes()
cap = json.loads(Path(sys.argv[2]).read_text())['caps'][0]
assert sha256(data).hexdigest() == cap['rows_sha256']
groups = {(a['frequent'], a['products'], a['distinct_min'], a['distinct_max']): a['surviving_directions']
          for a in cap['groups']}
kept = 0
for i, line in enumerate(data.decode().splitlines()):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = map(int, line.split())
    floor = max(120+c+(c+3)//4, 121 if p<40 else 120)
    if 4*p < 152+3*c+(c+3)//4 or p <= 38:
        floor = max(floor, (488+5*c)//4)
    b = [4+m4, r9+c-22]
    upper = min(min((n0+s+32+2*d)//2,s+n1+d) for s in b)
    for distinct in groups[c,p,floor-2*p,upper]:
        slack = [(c+2*(s+n0+d)+4*p-32-2*floor)//2 for s in b]
        clean = [(4*(s+n0+d)+8*p-544)//3 for s in b]
        print(i,distinct,*slack,*clean,'|',line.strip())
        kept += 1
assert kept == cap['surviving_rows']
