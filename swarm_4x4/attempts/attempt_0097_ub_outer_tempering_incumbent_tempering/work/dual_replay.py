"""Replay exact dual witnesses across fixed-route single relocations."""
import sys
from collections import Counter, deque
from pathlib import Path

from price_boundary import SCALE, TARGET, price, relocations
from exact_alloc import extract_liveness_and_cliques, parse_ir_to_ssa

root=Path(sys.argv[1])
initial,_=parse_ir_to_ssa(root.read_text())
_,_,_,read_weights,_,_=extract_liveness_and_cliques(initial)
certificates=deque(maxlen=10)

def capture(mapping, rows):
    priced = [[w*t*SCALE for t in range(1,9)] for w in read_weights]
    total=0
    supports=set()
    for clique,tier,cap,weight in rows:
        total+=cap*weight
        mapped=tuple(mapping[v] for v in clique)
        supports.add(mapped)
        for v in mapped:
            priced[v][tier]+=weight
    assert sum(min(w) for w in priced)-total>TARGET*SCALE
    certificates.appendleft(tuple(supports))

status, bound, _=price(initial,capture=lambda rows: capture(range(len(read_weights)),rows))
assert status=='dual' and bound==665

def replay(candidate, mapping):
    nm, birth, end, _, _, _ = extract_liveness_and_cliques(candidate)
    times = [0]*nm
    for i,v in enumerate(mapping):
        times[v]=(1<<end[i])-(1<<birth[i])
    for support in certificates:
        for clique in support:
            common=times[clique[0]]
            for v in clique[1:]:
                common &= times[v]
                if common==0:
                    break
            if common==0:
                break
        else:
            return True
    return False

counts=Counter()
for (i,j),candidate in relocations(initial):
    mapping=list(range(len(read_weights)))
    mapping.insert(32+j,mapping.pop(32+i))
    if replay(candidate,mapping):
        counts["replayed"]+=1
    else:
        status, bound, ir=price(candidate,capture=lambda rows: capture(mapping,rows))
        counts[status]+=1
        if ir:
            Path(sys.argv[2]).write_text(ir)
            print('exit',(i,j),bound,flush=True)
            break
        if status!='dual':
            print((i,j),status,bound,flush=True)
    if sum(counts.values())%250==0:
        print(dict(counts),flush=True)
print('finished',dict(counts),flush=True)
