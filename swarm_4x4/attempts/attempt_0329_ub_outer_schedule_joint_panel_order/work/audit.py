"""Score complete IR and compare reduction trees and live pressure."""
from pathlib import Path
from collections import Counter
import sys
from pilot import ea


def describe(path, panel):
    raw = path.read_text()
    score = ea.verify_and_score_ir(raw)
    pg, _ = ea.parse_ir_to_ssa(raw)
    sem = ea.decompile_semantics(pg)
    selected = {v for v, (tag,c,m) in sem.items() if tag == "C" and c in panel}
    active = 0
    cuts = []
    adds = []
    skeleton = []
    mulcopy = []
    fixed_ids = dict(enumerate(range(32)))
    for op in pg.ops:
        key = (op.code, sem[op.dest], tuple(sorted(sem[v] for v in op.srcs)))
        if op.dest not in selected or op.code != "add":
            fixed_ids[op.dest] = 32+len(skeleton)
            skeleton.append((key,tuple(sorted(fixed_ids[v] for v in op.srcs))))
            if op.code in ("mul", "copy"):
                mulcopy.append(key)
            if op.dest in selected:
                active += 1
            cuts.append(active)
        else:
            mask = sem[op.dest][2]
            active -= 1 + (mask == 15)
            adds.append((len(skeleton), sem[op.dest][1], mask, key[-1]))
    _, cost, exact = ea.solve_tier_exact(pg,cutoff=score+1,max_tier=8,time_limit=5)
    print(path, score, "optimal_alloc", exact and cost == score, "area", sum(cuts),
          "peak", max(cuts), "ops", Counter(op.code for op in pg.ops), flush=True)
    print("additions (fixed cut, output, result mask, operand semantics)", adds, flush=True)
    return skeleton, mulcopy


if __name__ == "__main__":
    panel = list(map(int, sys.argv[1].split(",")))
    anchor, mulcopy = describe(Path(sys.argv[2]),panel)
    for path in sys.argv[3:]:
        s, m = describe(Path(path),panel)
        print("fixed skeleton matches", anchor == s, "mul/copy sequence matches", mulcopy == m)
