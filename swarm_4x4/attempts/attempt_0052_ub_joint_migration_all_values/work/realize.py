"""Find a physically feasible ordering of simultaneous migrations from an integral LP witness."""

import argparse
import json
from pathlib import Path
from functools import lru_cache

import numpy as np
from full_gaps import problem
from adjoint import tools_for


def realize(ea, pg, info, x):
    live, position, uses, end = info
    if np.any((x > 1e-6) & (x < 1 - 1e-6)):
        raise ValueError("Fractional primal plan")
    tier = {(t, v): 1 + int(np.argmax(x[k : k + 7])) for (t, v), k in position.items()}
    capacity = (0, 1, 3, 5, 7, 9, 11, 13)
    ss = {v: v for v in range(32)}
    assigned = [tier[0, v] for v in range(32)]
    ops = []
    arithmetic = [op.code for op in pg.ops if op.code != "copy"]
    blocks = []

    def emit(code, vs, ti):
        d = len(assigned)
        assigned.append(ti)
        ops.append(ea.SSAOp(code, d, tuple(vs)))
        return d

    for t, code in enumerate(arithmetic):
        d = 32 + t
        moved = [
            v for v in live[t] if (t + 1, v) in tier and tier[t + 1, v] != tier[t, v]
        ]
        deaths = {v for v in uses[t] if end[v] == t}
        events = [*moved, d]
        deltas = []
        blocked_before_op = set(moved) & set(uses[t])
        for v in events:
            delta = [0] * 8
            if v == d:
                for u in deaths:
                    delta[tier[t, u]] -= 1
            else:
                delta[tier[t, v]] -= 1
            delta[tier[t + 1, v]] += 1
            deltas.append(delta)
        initial = tuple(
            [0] + [sum(tier[t, v] == s for v in live[t]) for s in range(1, 8)]
        )

        @lru_cache(None)
        def order(mask, counts):
            if mask == 0:
                return ()
            for i, v in enumerate(events):
                if not (mask >> i) & 1:
                    continue
                if v in blocked_before_op and (mask >> (len(events) - 1)) & 1:
                    continue
                after = tuple(a + b for a, b in zip(counts, deltas[i]))
                if any(a > b for a, b in zip(after, capacity)):
                    continue
                nxt = order(mask ^ (1 << i), after)
                if nxt is not None:
                    return (v,) + nxt
            return None

        seq = order((1 << len(events)) - 1, initial)
        if seq is None:
            blocks.append(
                {
                    "gap": t,
                    "events": [
                        (v, None if v == d else tier[t, v], tier[t + 1, v])
                        for v in events
                    ],
                    "uses": uses[t],
                    "deaths": list(deaths),
                    "counts": initial,
                }
            )
            continue
        if blocks:
            continue
        for v in seq:
            if v == d:
                ss[v] = emit(code, [ss[u] for u in uses[t]], tier[t + 1, v])
            else:
                ss[v] = emit("copy", [ss[v]], tier[t + 1, v])
    if blocks:
        return None, None, blocks
    result = ea.SSAProgram(ops, tuple(ss[v] for v in uses[-1]))
    n, b, e, r, *_ = ea.extract_liveness_and_cliques(result)
    ir = ea.emit_ir_from_ssa(result, ea.color_tiers_fast(n, b, e, r, assigned))
    cost = ea.verify_and_score_ir(ir)
    return ir, cost, []


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["root", "seed", "x", "out"]:
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    ea = tools_for(a.root.resolve())
    pg, _ = ea.parse_ir_to_ssa(a.seed.read_text())
    info, _, _ = problem(ea, pg)
    x = np.load(a.x, allow_pickle=False)
    ir, cost, blocks = realize(ea, pg, info, x)
    print(json.dumps({"cost": cost, "blocked": blocks}), flush=True)
    if ir is not None:
        a.out.write_text(ir)


if __name__ == "__main__":
    main()
