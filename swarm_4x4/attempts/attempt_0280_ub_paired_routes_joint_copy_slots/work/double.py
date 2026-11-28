"""Fit adjacent relay handoffs into the same physical trace."""
from itertools import product
from pathlib import Path

from triple import ea, input_routes, rebuild, describe

here = Path(__file__).resolve().parent
p, _ = ea.parse_ir_to_ssa((here/'control.ir').read_text())
best = (10**9, ())
for a, b, c, d, e in product((97,98),(98,102,106),(109,111,112,113),(None,113,117),(80,81,82)):
    if d is not None and c>d:
        continue
    part_b = (1,2,2,2) if b<106 else (1,1,2,2)
    part_c = (1,2,2,2)
    routes = {30:((a,b),part_b),29:((c,c if d is None else d),part_c),31:((e,),(1,)*4)}
    q = rebuild(p, routes)
    addr, score, exact = ea.solve_tier_exact(q,max_tier=8,time_limit=2)
    assert exact and addr
    paths = [describe(q,addr,r) for r in (30,29)]
    print(a,b,c,d,e,score,paths,flush=True)
    quality = (sum(x[3]>0 for x in paths),sum(len(set(x[1])) for x in paths))
    if score < best[0] or score == best[0] and quality > best[1]:
        best = (score, quality)
        print('witness',routes,paths,score,flush=True)
        (here/'double.ir').write_text(ea.emit_ir_from_ssa(q,addr))
