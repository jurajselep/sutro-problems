"""Compare proposal semantics, pressure, order and placed read cost."""
from collections import Counter
import sys
from panel import WORK, Panel, ea, signature


def describe(name,panel_outputs):
    text = (WORK/name).read_text()
    pg, addr = ea.parse_ir_to_ssa(text)
    sem = ea.decompile_semantics(pg)
    p = Panel(pg,panel_outputs)
    counts = Counter()
    for op in pg.ops:
        counts[op.code] += sum(ea.addr_cost(addr[v]) for v in op.srcs)
    counts['exit'] = sum(ea.addr_cost(addr[v]) for v in pg.outputs)
    _, birth, death, _, _, width = ea.extract_liveness_and_cliques(pg)
    end = len(p.fixed)+1
    area = sum(end-i-1 for i in p.leaves) - sum((end-slot)*(1+((a|b)==15))
                                                for slot,(_,a,b) in zip(p.slots,p.original))
    cut = Counter(i+1 for i in p.leaves)
    for gap, (_,a,b) in zip(p.slots,p.original):
        cut[gap] -= 1 + ((a|b)==15)
    live = peak = integral = 0
    for gap in range(end):
        live += cut[gap]
        peak = max(peak,live)
        integral += live
    assert integral == area and live == 0
    print(name,'total',ea.verify_and_score_ir(text),'costs',dict(counts),'width',width,
          'all SSA area',sum(b-a for a,b in zip(birth,death)),
          'panel area',area,'panel peak',peak)
    print('trees',{c:signature(p.original,c) for c in panel_outputs})
    print('merges',[(s, event) for s,event in zip(p.slots,p.original)])
    return [(op.code,sem[op.dest],*[sem[s] for s in op.srcs]) for op in p.fixed]


if __name__ == '__main__':
    panel = tuple(map(int,sys.argv[1].split(',')))
    assert describe('control.ir',panel) == describe(sys.argv[2],panel)
