"""Replay and select one (already scored) full trace, then emit its exact coloring."""
import argparse
from pathlib import Path

from panel468 import W, base, ea, ops, recolor, releases

p = argparse.ArgumentParser()
p.add_argument('order',type=Path)
p.add_argument('--select',action='store_true')
args = p.parse_args()
order = tuple(map(int,args.order.read_text().split()))
assert sorted(order) == list(range(len(ops)))
cost, exact, ir = recolor(order, 20)
assert exact and ir
earlier = releases(order)
assert earlier
print('EXACT',cost,'RELEASES',earlier)
pg = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
for name,p in [('dispatch',base),('new',pg)]:
    _,birth,end,reads,_,peak = ea.extract_liveness_and_cliques(p)
    print(name,'PEAK',peak,'TOTAL SPAN',sum(e-b for b,e in zip(birth,end)))
    semantics = ea.decompile_semantics(p)
    for label,_,_ in earlier:
        print(label, [(v,birth[v],end[v]-1,reads[v])
                      for v,t in semantics.items() if t == label])
if args.select:
    (W.parent/'candidate'/'best_4x4.ir').write_text(ir)
    (W/'selected.order').write_text(' '.join(map(str,order))+'\n')
