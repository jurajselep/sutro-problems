"""Optimize optional simultaneous-chain migration choices for a fixed arithmetic trace."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix
from adjoint import tools_for


def make(ea, pg, physical, mode, stride=0):
    roots = {v: v for v in range(32)}
    for op in pg.ops:
        roots[op.dest] = roots[op.srcs[0]] if op.code == "copy" else op.dest
    future = {v: [] for v in set(roots.values())}
    for i, op in enumerate(pg.ops):
        if op.code != "copy":
            for s in op.srcs:
                future[roots[s]].append(i)
    for v in pg.outputs:
        future[roots[v]].append(len(pg.ops))
    # Match each current root to its live split segment and preserve original witness as warm start.
    last = {v: v for v in range(32)}
    hints = {v: ea.addr_cost(physical[v]) for v in range(32)}
    current_tier = hints.copy()
    inst = []
    reloc = []

    def emit(code, ss, t):
        d = 32 + len(inst)
        inst.append(ea.SSAOp(code, d, tuple(ss)))
        hints[d] = t
        return d

    def split(r, t):
        old = last[r]
        new = emit("copy", [old], t)
        reloc.append((old, new))
        last[r] = new

    for i, op in enumerate(pg.ops):
        if stride and i % stride == 0:
            for r in sorted(last):
                if (r < 32 or mode == "all") and future[r] and i < future[r][-1]:
                    split(r, current_tier[r])
        if op.code == "copy":
            r = roots[op.dest]
            current_tier[r] = ea.addr_cost(physical[op.dest])
            split(r, current_tier[r])
            continue
        for s in op.srcs:
            r = roots[s]
            if (
                mode != "baseline"
                and (r < 32 or mode == "all")
                and future[r][0] <= i <= future[r][-1]
            ):
                split(r, current_tier[r])
        ss = [last[roots[s]] for s in op.srcs]
        current_tier[op.dest] = ea.addr_cost(physical[op.dest])
        last[op.dest] = emit(op.code, ss, current_tier[op.dest])
    return ea.SSAProgram(inst, tuple(last[roots[v]] for v in pg.outputs)), reloc, hints


def decode(ea, pg, ts):
    ids = {k: k for k in range(32)}
    tiers = ts[:32]
    ops = []
    for op in pg.ops:
        if op.code == "copy" and ts[op.dest] == ts[op.srcs[0]]:
            ids[op.dest] = ids[op.srcs[0]]
            continue
        ids[op.dest] = 32 + len(ops)
        tiers.append(ts[op.dest])
        ops.append(ea.SSAOp(op.code, ids[op.dest], tuple(ids[v] for v in op.srcs)))
    new = ea.SSAProgram(ops, tuple(ids[v] for v in pg.outputs))
    n, b, e, r, _, _ = ea.extract_liveness_and_cliques(new)
    out = ea.emit_ir_from_ssa(new, ea.color_tiers_fast(n, b, e, r, tiers))
    return out, ea.verify_and_score_ir(out)


def solve(ea, pg, reloc, goal, time_limit, output):
    nV, b, e, reads, cliques, _ = ea.extract_liveness_and_cliques(pg)
    nt = 7
    nx = nV * nt
    ncols = nx + len(reloc) * nt
    c = np.zeros(ncols)
    c[:nx] = (np.asarray(reads)[:, None] * np.arange(1, nt + 1)).ravel()
    idx = lambda v, t: v * nt + t
    rr = []
    cc = []
    vv = []
    ub = []

    def row(terms, max_rhs):
        i = len(ub)
        ub.append(max_rhs)
        for col, coef in terms:
            rr.append(i)
            cc.append(col)
            vv.append(coef)

    for v in range(nV):
        row([(idx(v, t), 1) for t in range(nt)], 1)
    for clique in cliques:
        for t in range(nt):
            if len(clique) > 2 * t + 1:
                row([(idx(v, t), 1) for v in clique], 2 * t + 1)
    # Only charge a source read when its two consecutive segments occupy different tiers.
    for j, (v, w) in enumerate(reloc):
        for t in range(nt):
            y = nx + j * nt + t
            c[y] = t + 1
            c[idx(v, t)] -= t + 1
            row([(idx(v, t), 1), (idx(w, t), -1), (y, -1)], 0)
    A = coo_matrix((vv, (rr, cc)), shape=(len(ub), ncols)).tocsc()
    ub = np.asarray(ub)
    lo = np.full(len(ub), -np.inf)
    lo[:nV] = 1
    res = linprog(
        c,
        A_ub=A[nV:],
        b_ub=ub[nV:],
        A_eq=A[:nV],
        b_eq=ub[:nV],
        bounds=(0, 1),
        method="highs",
        options={"threads": 1},
    )
    if not res.success:
        raise RuntimeError(res.message)
    fractional = int(np.count_nonzero((res.x[:nx] > 1e-6) & (res.x[:nx] < 1 - 1e-6)))
    print(
        json.dumps(
            {
                "vars": ncols,
                "rows": len(ub),
                "lp": res.fun,
                "fractional": fractional,
            }
        ),
        flush=True,
    )
    if goal is not None and res.fun > goal + 1e-6:
        return

    def output_for(x):
        ts = [int(v) for v in x[:nx].reshape(nV, nt).argmax(axis=1) + 1]
        return decode(ea, pg, ts)

    if fractional == 0:
        out, cost = output_for(res.x)
        assert abs(cost - res.fun) < 1e-4
        output.write_text(out)
        print("Verified LP optimum", cost)
        return
    res = milp(
        c,
        integrality=np.r_[np.ones(nx), np.zeros(ncols - nx)],
        bounds=Bounds(np.zeros(ncols), np.ones(ncols)),
        constraints=LinearConstraint(A, lo, ub),
        options={"time_limit": time_limit, "mip_rel_gap": 0, "threads": 1},
    )
    print(
        json.dumps(
            {"status": str(res.message), "cost": res.fun, "dual": res.mip_dual_bound}
        ),
        flush=True,
    )
    if res.x is not None:
        out, cost = output_for(res.x)
        assert abs(cost - res.fun) < 1e-4
        output.write_text(out)
        print("Verified", cost, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("seed", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--stride", type=int, default=0)
    p.add_argument("--mode", choices=["baseline", "inputs", "all"], default="inputs")
    p.add_argument("--goal", type=int, default=666)
    p.add_argument("--seconds", type=float, default=4)
    a = p.parse_args()
    ea = tools_for(a.root.resolve())
    pg, phys = ea.parse_ir_to_ssa(a.seed.read_text())
    pg, reloc, hints = make(ea, pg, phys, a.mode, a.stride)
    try:
        hint_cost = decode(ea, pg, [hints[i] for i in range(32 + len(pg.ops))])[1]
        print("seed hint", hint_cost, flush=True)
    except (ValueError, AssertionError, RuntimeError) as exc:
        print(
            "Seed tier assignment infeasible after linearizing its copy forks",
            exc,
            flush=True,
        )
    solve(ea, pg, reloc, a.goal, a.seconds, a.out)


if __name__ == "__main__":
    main()
