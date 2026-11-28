"""Replay full allocations immediately around a known B[3,2] staging transition."""
from pathlib import Path
from itertools import product

from triple import ea, input_routes, rebuild, describe

here = Path(__file__).resolve().parent
p, _ = ea.parse_ir_to_ssa((here/'control.ir').read_text())
best = (10**9, ())
for first, second, left, right in product(range(95,99),range(97,100),(80,82),(109,112,113)):
    if first > second or second > 102:
        continue
    routes = {30:((first,second),(1,2,2,2)),31:((left,),(1,)*4),29:((right,),(1,)*4)}
    q = rebuild(p, routes)
    addr, score, exact = ea.solve_tier_exact(q,max_tier=8,time_limit=2)
    assert exact and addr
    route,tiers,part,between = describe(q,addr,30)
    print(first,second,left,right,score,tiers,between,flush=True)
    quality = (between > 0, tiers[0] > tiers[1] > tiers[2], len(set(tiers)), between)
    if score < best[0] or score == best[0] and quality > best[1]:
        best = (score, quality)
        print('witness',routes,route,score,flush=True)
        (here/'local.ir').write_text(ea.emit_ir_from_ssa(q,addr))
