"""Relax all unforked-copy placements on a fixed arithmetic trace into simultaneous gap transitions."""

import argparse
import json
from pathlib import Path
from collections import Counter

import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from adjoint import tools_for
from certify import check


def problem(ea, program, unbounded_top=False):
    root = {v: v for v in range(32)}
    operations = []
    for op in program.ops:
        if op.code == "copy":
            root[op.dest] = root[op.srcs[0]]
        else:
            d = 32 + len(operations)
            operations.append(tuple(root[s] for s in op.srcs))
            root[op.dest] = d
    operations.append(tuple(root[v] for v in program.outputs))
    end = {v: t for t, ss in enumerate(operations) for v in ss}
    n = 32 + len(operations) - 1
    if set(end) != set(range(n)):
        raise ValueError("Unused intermediate value")
    tiers = 7
    live = [
        [v for v in range(n) if (v < 32 or v - 32 < t) and t <= end[v]]
        for t in range(len(operations))
    ]
    position = {}
    c = []
    for t, vs in enumerate(live):
        rd = Counter(operations[t])
        for v in vs:
            position[t, v] = len(c)
            c.extend((s + 1) * rd[v] for s in range(tiers))
    eq = []
    le = []
    rhs = []
    for t, vs in enumerate(live):
        for s in range(tiers):
            if len(vs) > 2 * s + 1:
                r = len(rhs)
                rhs.append(len(vs) if unbounded_top and s == tiers - 1 else 2 * s + 1)
                le.extend((r, position[t, v] + s, 1) for v in vs)
        for v in vs:
            offset = position[t, v]
            row = len(eq) // tiers
            eq.extend((row, offset + s, 1) for s in range(tiers))
            if (t + 1, v) in position:
                for s in range(tiers):
                    col = len(c)
                    c.append(s + 1)
                    row = len(rhs)
                    rhs.append(0)
                    le.extend(
                        [
                            (row, offset + s, 1),
                            (row, position[t + 1, v] + s, -1),
                            (row, col, -1),
                        ]
                    )

    # Immediately after each arithmetic op, all survivors still occupy their pre-op
    # tiers. A single newly born result must fit. Charge moves out of its birth tier.
    births = {}
    for t in range(len(operations) - 1):
        d = 32 + t
        birth = len(c)
        births[d] = birth
        c.extend([0] * tiers)
        r = len(eq) // tiers
        eq.extend((r, birth + s, 1) for s in range(tiers))
        survivors = [v for v in live[t] if end[v] > t]
        for s in range(tiers):
            cap = len(survivors) + 1 if unbounded_top and s == tiers - 1 else 2 * s + 1
            if len(survivors) + 1 > cap:
                r = len(rhs)
                rhs.append(cap)
                le.extend((r, position[t, v] + s, 1) for v in survivors)
                le.append((r, birth + s, 1))
            col = len(c)
            c.append(s + 1)
            row = len(rhs)
            rhs.append(0)
            le.extend(
                [(row, birth + s, 1), (row, position[t + 1, d] + s, -1), (row, col, -1)]
            )

    def sparse(entries, nrows):
        row, col, data = zip(*entries)
        return coo_matrix((data, (row, col)), shape=(nrows, len(c))).tocsc()

    return (
        (live, position, operations, end),
        np.asarray(c),
        dict(
            A_eq=sparse(eq, len(eq) // tiers),
            b_eq=np.ones(len(eq) // tiers, dtype=int),
            A_ub=sparse(le, len(rhs)),
            b_ub=rhs,
            bounds=(0, 1),
        ),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("seed", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--unbounded-top", action="store_true")
    parser.add_argument("--seconds", type=int, default=75)
    a = parser.parse_args()
    ea = tools_for(a.root.resolve())
    pg, _ = ea.parse_ir_to_ssa(a.seed.read_text())
    info, c, model = problem(ea, pg, a.unbounded_top)
    if a.replay:
        with np.load(a.certificate, allow_pickle=False) as data:
            p, q, scale = data["eq"], data["le"], int(data["scale"])
    else:
        res = linprog(
            c,
            **model,
            method="highs-ipm",
            options={"threads": 1, "time_limit": a.seconds},
        )
        if not res.success:
            raise RuntimeError(res.message)
        scale = 10**6
        p = np.rint(res.eqlin.marginals * scale).astype(np.int64)
        q = np.minimum(0, np.rint(res.ineqlin.marginals * scale)).astype(np.int64)
        np.savez_compressed(a.certificate, eq=p, le=q, scale=scale)
        k = len(info[1]) * 7
        frac = int(np.count_nonzero((res.x[:k] > 1e-7) & (res.x[:k] < 1 - 1e-7)))
        np.save(a.certificate.with_suffix(".x.npy"), res.x)
        print("LP", res.fun, "fractional tier assignments", frac, flush=True)
    print(
        json.dumps(
            {
                "vars": len(c),
                "rows": len(model["b_eq"]) + len(model["b_ub"]),
                "replay": a.replay,
                **check(c, model, p, q, scale),
            }
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
