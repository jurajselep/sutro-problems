"""Retiming B[3,3] with an alternate reduction near the transferred capture."""
from collections import Counter
from itertools import product
import time

from coalesce import HERE, ea, graph, valid, check


def main():
    stop=time.monotonic()+60
    seen=set()
    counts=Counter()
    for name in ('exchange_665_b19330ef40.ir','compact_665_093f885732.ir'):
        p,_=ea.parse_ir_to_ssa((HERE/name).read_text())
        for cell,tree,after in product((15,11,7),range(15),(0,1,2)):
            q=ea.rebuild_reduction_trees(p,{cell:(tree,0,0,after)})
            rt,uses=graph(q)
            for stage in (v for v in rt if v>=32 and rt[v]==31):
                first=min(v for v,_ in uses[stage])-32
                moves={stage-32,first,first-1,first-2}
                for gap in sorted(moves):
                    if time.monotonic()>=stop:
                        print('time limit',dict(counts),flush=True)
                        return
                    ops=q.ops[:]
                    ops.insert(gap,ops.pop(stage-32))
                    route=valid(ops,q.outputs)
                    if route is None:
                        continue
                    key=tuple(route.ops),route.outputs
                    if key in seen:
                        continue
                    seen.add(key)
                    score,ir,exact=check(route,666)
                    counts[score,bool(ir),exact]+=1
                    if ir:
                        print('witness',name,cell,tree,after,gap,score,flush=True)
                        if score<665:
                            (HERE/'tree_gain.ir').write_text(ir)
                            return
    print('summary',dict(counts),flush=True)


if __name__ == '__main__':
    main()
