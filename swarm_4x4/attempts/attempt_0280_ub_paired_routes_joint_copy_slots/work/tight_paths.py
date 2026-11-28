"""Screen each input for a distinct-tier two-hop chain attaining its tight price budget."""
import json
from pathlib import Path
from collections import defaultdict

from overlap_tables import CAPACITY, RootGraph, Trace, bits, np, timeline

PARTITIONS = ((0,1,2,2),(1,0,2,2),(1,1,2,2),(1,2,2,2))
PREFIXES = {p[:n] for p in PARTITIONS for n in range(5)}


def allowed_path(graph, root, trace, events, separated):
    """Carry the actual parent bits and arithmetic read history over tight edges."""
    paths = {(0, (), -1, ())}
    gap = 0
    for t,edges in sorted(graph.layers.items()):
        event = events[t]
        reading = event.kind == 'pre' and any(trace.root[v] == root for v in event.op.src)
        outgoing = defaultdict(list)
        for before,after,new in edges:
            outgoing[before].append((after,new))
        extend = set()
        for mask, roles, first_gap, prefix in paths:
            for after,new in outgoing[mask]:
                next_roles, next_gap, next_prefix = roles, first_gap, prefix
                if t == 0:
                    next_roles = (after,)
                if new:
                    if len(roles)>=3 or new in roles or mask & -mask != roles[-1]:
                        continue
                    if len(roles)==2 and separated and first_gap==gap:
                        continue
                    next_roles = (*roles,new)
                    next_gap = gap if len(roles)==1 and separated else -1
                if reading:
                    next_prefix = (*prefix,next_roles.index(after & -after))
                    if next_prefix not in PREFIXES:
                        continue
                extend.add((after,next_roles,next_gap,next_prefix))
        if not extend:
            return set()
        paths = extend
        gap += event.kind == 'arith'
    return {(roles,prefix) for _,roles,_,prefix in paths if len(roles)==3 and len(prefix)==4}


def main():
    dual = json.loads(Path('work/dual_replay.json').read_text())
    trace = Trace('work/control.ir')
    events = timeline(trace, set(range(32)), dual['gap_caps'])
    prices = np.zeros((2 * len(trace.arithmetic) + 2, 7), dtype=np.int64)
    for cut,band,charge in dual['prices']:
        prices[cut,band-1] = charge
    masks = np.array([[int(bool(mask & bit)) for bit in CAPACITY] for mask in range(128)])
    price = prices @ masks.T
    counts = []
    for root in range(32):
        allowed = {}
        for event in events:
            if event.cut is not None:
                mask = np.zeros(128,dtype=bool)
                mask[dual['allowed'].get(f'{root},{event.cut}',[])] = True
                allowed[event.cut] = mask
        graph = RootGraph(root,3,True,trace,events,price,dual['budgets'][str(root)],
                          dual['cost_scale'],allowed,True)
        found = [allowed_path(graph,root,trace,events,s) for s in (False,True)] if graph.layers else [set(),set()]
        counts.append(tuple(map(len,found)))
        print('root',root,'allowed signatures',counts[-1], 'separated',sorted(found[1]),flush=True)
    print('roots with paths',tuple(sum(c[i]>0 for c in counts) for i in range(2)),flush=True)


if __name__ == '__main__':
    main()
