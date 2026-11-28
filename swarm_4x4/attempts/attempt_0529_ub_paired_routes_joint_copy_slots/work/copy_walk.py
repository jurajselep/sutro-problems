"""Search the copy-write commutations around the two-hop boundary."""
from collections import Counter
from pathlib import Path
import random

from pilot import ea, input_routes, routed

HERE = Path(__file__).resolve().parent

def main():
    rng=random.Random(529)
    base, _ = ea.parse_ir_to_ssa((HERE/'relay_seed.ir').read_text())
    _, copies, uses = input_routes(base)
    order = [(i,g) for c in copies for i in c for g in range(max(0,i-6),min(len(base.ops),i+8)) if g not in (i,i+1)]
    rng.shuffle(order)
    best, seen, counts = 668, {tuple(base.ops)}, Counter()
    for i,g in order:
        trace=routed(base,((g,(i,)),),{})
        if trace is None or tuple(trace.ops) in seen:
            continue
        seen.add(tuple(trace.ops))
        addresses, score, exact = ea.solve_tier_exact(trace,max_tier=8,cutoff=best+1,time_limit=1)
        counts[score if addresses and exact else 'excluded' if score<10**9 else 'unresolved']+=1
        if addresses and exact and score<best:
            best=score
            ir=ea.emit_ir_from_ssa(trace,addresses)
            assert ea.verify_and_score_ir(ir)==score
            (HERE/'walk.ir').write_text(ir)
            (HERE/'walk.recipe').write_text(repr((i,g,score))+'\n')
            print('witness',i,g,score,flush=True)
    print(len(seen)-1,dict(counts),flush=True)

if __name__=='__main__':
    main()
