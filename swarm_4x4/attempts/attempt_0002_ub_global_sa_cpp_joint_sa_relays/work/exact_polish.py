#!/usr/bin/env python3
"""Exact 7-Tier MILP / CP-SAT Address-Coloring Polisher for 4x4 Matmul IRs.

By interval-graph chordal perfection (chi = omega), exact physical address
allocation over positive integers with cost ceil(sqrt(a)) reduces 100%
equivalently to assigning each SSA interval v to a tier t in 1..8 of capacity
2t - 1, then greedily coloring each tier by start time into [(t-1)^2+1 .. t^2].
This shrinks the MILP from ~8,000 vars / ~6,500 rows to ~1,150 vars / ~800 rows.

Usage (from work/):
  /home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python exact_polish.py \
      ../candidate/best_4x4.ir neutral_667_free11.ir pool_cand_*.ir \
      --out ../candidate/best_4x4.ir
"""
from __future__ import annotations

import argparse
import glob
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

REPO_ROOT = Path("/home/mnau/Projects/sutro-problems")
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
import matmul  # noqa: E402


def addr_cost(a: int) -> int:
    return math.isqrt(a - 1) + 1


def ir_to_ssa(ir_text: str):
    inputs, ops, outputs = matmul._parse(ir_text)
    cur = {a: idx for idx, a in enumerate(inputs)}
    ssa_ops = []
    for head, oprs in ops:
        vid = 32 + len(ssa_ops)
        if head == "copy":
            ssa_ops.append((head, [cur[oprs[1]]]))
        else:
            s1, s2 = (oprs[1], oprs[2]) if len(oprs) == 3 else (oprs[0], oprs[1])
            ssa_ops.append((head, [cur[s1], cur[s2]]))
        cur[oprs[0]] = vid
    out_vals = [cur[a] for a in outputs]
    return ssa_ops, out_vals


def compute_intervals(ssa_ops, out_vals):
    M = len(ssa_ops)
    V = 32 + M
    birth = [-1] * 32 + list(range(M))
    end = [0] * 32 + [i + 1 for i in range(M)]
    reads = [0] * V
    for i, (_head, srcs) in enumerate(ssa_ops):
        for s in srcs:
            reads[s] += 1
            if i > end[s]:
                end[s] = i
    for ov in out_vals:
        reads[ov] += 1
        end[ov] = M
    return M, V, birth, end, reads


def solve_exact_tier_milp(ssa_ops, out_vals, n_tiers: int = 8, time_limit: float = 30.0):
    M, V, birth, end, reads = compute_intervals(ssa_ops, out_vals)
    nX = V * n_tiers
    c = np.zeros(nX, dtype=float)
    for v in range(V):
        for ti in range(n_tiers):
            c[v * n_tiers + ti] = reads[v] * (ti + 1)

    row_idx = []
    col_idx = []
    data = []
    lb = []
    ub = []
    r_id = 0

    # 1) Each value gets exactly 1 tier
    for v in range(V):
        for ti in range(n_tiers):
            row_idx.append(r_id)
            col_idx.append(v * n_tiers + ti)
            data.append(1.0)
        lb.append(1.0)
        ub.append(1.0)
        r_id += 1

    # 2) Gap capacity <= 2t - 1 for tiers 1 .. n_tiers-1 (last tier uncapacitated tail)
    for g in range(M + 1):
        live = [v for v in range(V) if birth[v] < g <= end[v]]
        if not live:
            continue
        for ti in range(n_tiers - 1):
            cap = 2 * (ti + 1) - 1
            if len(live) <= cap:
                continue
            for v in live:
                row_idx.append(r_id)
                col_idx.append(v * n_tiers + ti)
                data.append(1.0)
            lb.append(-np.inf)
            ub.append(float(cap))
            r_id += 1

    A_csc = csc_matrix((data, (row_idx, col_idx)), shape=(r_id, nX))
    res = milp(
        c=c,
        integrality=np.ones(nX),
        bounds=Bounds(0.0, 1.0),
        constraints=LinearConstraint(A_csc, np.array(lb), np.array(ub)),
        options={"time_limit": time_limit, "mip_rel_gap": 0.0},
    )
    if not res.success or res.status != 0 or res.x is None:
        raise RuntimeError(f"HiGHS tier MILP did not prove optimality: {res.message}")

    x = np.rint(res.x).astype(int).reshape(V, n_tiers)
    tier_of = [int(np.argmax(x[v])) + 1 for v in range(V)]

    # Exact chordal greedy interval coloring per tier
    assign = [0] * V
    for t in range(1, n_tiers + 1):
        vs = [v for v in range(V) if tier_of[v] == t]
        if not vs:
            continue
        vs.sort(key=lambda v: (birth[v], end[v]))
        lo = (t - 1) * (t - 1) + 1
        cap = 2 * t - 1 if t < n_tiers else V
        slot_end = [-2] * cap
        for v in vs:
            for s in range(cap):
                if slot_end[s] <= birth[v]:
                    slot_end[s] = end[v]
                    assign[v] = lo + s
                    break
            else:
                raise RuntimeError(f"Chordal coloring overflow in tier {t}")

    return assign, int(round(res.fun))


def emit_ir(ssa_ops, out_vals, assign) -> str:
    lines = [",".join(str(assign[v]) for v in range(32))]
    for i, (head, srcs) in enumerate(ssa_ops):
        dst = assign[32 + i]
        lines.append(f"{head} {dst},{','.join(str(assign[s]) for s in srcs)}")
    lines.append(",".join(str(assign[ov]) for ov in out_vals))
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("inputs", nargs="+", help="IR files or globs to polish")
    ap.add_argument("--out", type=Path, default=Path("../candidate/best_4x4.ir"))
    args = ap.parse_args()

    paths: list[Path] = []
    for pat in args.inputs:
        matched = sorted(glob.glob(pat))
        if matched:
            paths.extend(Path(p) for p in matched)
        elif Path(pat).exists():
            paths.append(Path(pat))

    best_score = 667
    for p in paths:
        txt = p.read_text(encoding="utf-8")
        orig = matmul.score_4x4(txt)
        ssa_ops, out_vals = ir_to_ssa(txt)
        assign, milp_obj = solve_exact_tier_milp(ssa_ops, out_vals)
        polished = emit_ir(ssa_ops, out_vals, assign)
        ver = matmul.score_4x4(polished)
        if ver != milp_obj:
            raise AssertionError(f"MILP {milp_obj} != score_4x4 {ver}")
        print(f"{p.name:<32} orig={orig}  exact_milp={ver}")
        if ver < best_score:
            best_score = ver
            args.out.write_text(polished, encoding="utf-8")
            print(f"  -> NEW BEST {ver} written to {args.out}")


if __name__ == "__main__":
    main()
