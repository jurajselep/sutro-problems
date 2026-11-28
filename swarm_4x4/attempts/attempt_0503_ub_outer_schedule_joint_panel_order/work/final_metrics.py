"""Compare the retained IR and dispatch, then optimize its fixed trace independently."""
from collections import Counter
from pathlib import Path
import sys

from search import WORK, ea


def main():
    for path in (WORK/"control.ir", Path(sys.argv[1])):
        raw = path.read_text()
        pg,addresses = ea.parse_ir_to_ssa(raw)
        n,birth,end,reads,_,peak = ea.extract_liveness_and_cliques(pg)
        charges = Counter()
        for op in pg.ops:
            charges[op.code] += sum(ea.addr_cost(addresses[v]) for v in op.srcs)
        charges["exit"] = sum(ea.addr_cost(addresses[v]) for v in pg.outputs)
        semantic = ea.decompile_semantics(pg)
        spans = {semantic[v]:end[v]-birth[v] for v in range(32,n) if semantic[v][0]=="C"}
        print(path, ea.verify_and_score_ir(raw), "span",sum(e-b for b,e in zip(birth,end)),
              "peak",peak,dict(charges))
        print("three-term partials",sorted((i+1,x,span) for (kind,i,x),span in spans.items() if x.bit_count()==3))
        for tiers in (7,8):
            alloc, score, exact = ea.solve_tier_exact(pg,max_tier=tiers,time_limit=1.5)
            assert alloc is not None and ea.verify_and_score_ir(ea.emit_ir_from_ssa(pg,alloc)) == score
            print("allocation",tiers,score,exact)


if __name__ == "__main__":
    main()
