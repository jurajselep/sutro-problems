"""Greedy earliest merges with an enforced balanced pair in a shared panel."""
import random
import sys
from pathlib import Path
from collections import Counter

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea


def pilot(raw, outputs, seed):
    pg, _ = ea.parse_ir_to_ssa(raw)
    sem = ea.decompile_semantics(pg)
    rng = random.Random(seed)
    pair = dict(zip(outputs, rng.choices((3, 5, 6), k=len(outputs))))
    focus = rng.choice(outputs)
    pool = {c: {} for c in outputs}
    new = []
    last = max(i for i, op in enumerate(pg.ops) if op.code != "add" or sem[op.dest][1] not in pool)
    for index, op in enumerate(pg.ops):
        tag, c, mask = sem[op.dest]
        if tag == "C" and c in pool and op.code == "add":
            continue
        new.append(op)
        if tag == "C" and c in pool:
            pool[c][mask] = op.dest
        while True:
            choices = []
            for d, p in pool.items():
                if d == focus:
                    groups = (pair[d], pair[d] ^ 15, 15)
                    for target in groups:
                        xs = [m for m in p if m & target == m]
                        if len(xs) == 2 and xs[0] | xs[1] == target:
                            choices.append((d, *xs))
                elif len(p) >= 2:
                    xs = rng.sample(list(p), 2)
                    choices.append((d, *xs))
            if not choices:
                break
            if len(choices) == 1 and index < last and rng.random() < .34:
                break
            d, a, b = rng.choice(choices)
            p = pool[d]
            m = a | b
            dest = pg.outputs[d] if m == 15 else 200 + len(new)
            new.append(ea.SSAOp("add", dest, (p.pop(a), p.pop(b))))
            p[m] = dest
    assert all(set(p) == {15} for p in pool.values())
    return ea.canonicalize_ssa(ea.SSAProgram(new, pg.outputs))


if __name__ == "__main__":
    raw = (WORK/"control.ir").read_text()
    best = 999
    scores = Counter()
    for i in range(50):
        panel = ((0,4,8,12), (2,6,10,14), (6,7,10,11), (0,4,8,12,13))[i%4]
        pg = pilot(raw,panel,329+i)
        place, cost, exact = ea.solve_tier_exact(pg,max_tier=8, cutoff=min(best+3,700))
        scores[cost,exact,bool(place)] += 1
        if place and cost < best:
            best = cost
            ir = ea.emit_ir_from_ssa(pg,place)
            assert ea.verify_and_score_ir(ir) == cost
            (WORK/"pilot.ir").write_text(ir)
            print(i,panel,cost,exact,flush=True)
    print(scores,flush=True)
