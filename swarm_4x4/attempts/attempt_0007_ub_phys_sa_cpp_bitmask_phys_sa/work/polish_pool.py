#!/usr/bin/env python3
"""Exact Per-Tier (2t-1) HiGHS MILP + Bounded CP-SAT AddCumulative Polisher for Pool Candidates.

Reads all `pool_cand_*.ir` produced by `phys_sa` (plus `best_667.ir` sanity check),
verifies exact `2t-1` per-tier MILP coloring via `scipy.optimize.milp` (HiGHS),
and runs bounded OR-Tools CP-SAT `AddCumulative` topological rescheduling on top candidates
(testing both `max_tier=6` to hunt <=36-address spill-free schedules and `max_tier=7`).

Only writes to `../candidate/best_4x4.ir` if `matmul.score_4x4(ir) < 667` is certified.
"""
from __future__ import annotations

import sys
import time
from pathlib import Path

WORK_DIR = Path(__file__).resolve().parent
ATTEMPT_DIR = WORK_DIR.parent
REPO_ROOT = ATTEMPT_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import matmul  # noqa: E402
from matmul import matmul as mm  # noqa: E402
import numpy as np  # noqa: E402
from scipy.optimize import Bounds, LinearConstraint, milp  # noqa: E402
from scipy.sparse import lil_matrix  # noqa: E402


def extract_clean_ssa(ir: str):
    """Parse physical IR into a dead-copy-pruned SSA DAG."""
    input_addrs, ops, output_addrs = mm._parse(ir)
    mem_vid: dict[int, int] = {}
    for u, a in enumerate(input_addrs):
        mem_vid[a] = u

    ssa_ops: list[tuple[str, int, list[int]]] = []
    for step, (opc, oprs) in enumerate(ops):
        vid_out = 32 + step
        if opc == "copy":
            dst, src = oprs
            ssa_ops.append(("copy", vid_out, [mem_vid[src]]))
        else:
            if len(oprs) == 3:
                dst, s1, s2 = oprs
            else:
                dst, s2 = oprs
                s1 = dst
            ssa_ops.append((opc, vid_out, [mem_vid[s1], mem_vid[s2]]))
        mem_vid[dst] = vid_out

    out_vids = [mem_vid[a] for a in output_addrs]

    # Iteratively prune dead copies
    while True:
        used: set[int] = set(out_vids)
        for _opc, _vo, vins in ssa_ops:
            for v in vins:
                used.add(v)
        next_ops = [item for item in ssa_ops if not (item[0] == "copy" and item[1] not in used)]
        if len(next_ops) == len(ssa_ops):
            break
        ssa_ops = next_ops

    return ssa_ops, out_vids


def compute_ssa_liveness(ssa_ops, out_vids):
    """Compute exact birth, last_read, nreads for an ordered SSA op list."""
    T = len(ssa_ops)
    values = list(range(32)) + [vo for _opc, vo, _vins in ssa_ops]
    birth: dict[int, int] = {u: -1 for u in range(32)}
    last_read: dict[int, int] = {v: -1 for v in values}
    nreads: dict[int, int] = {v: 0 for v in values}

    for step, (_opc, vo, vins) in enumerate(ssa_ops):
        for v in vins:
            last_read[v] = step
            nreads[v] += 1
        birth[vo] = step

    for vo in out_vids:
        last_read[vo] = T
        nreads[vo] += 1

    # Ensure every input is live at least across gap 0 so all 32 inputs get distinct addresses
    for u in range(32):
        if last_read[u] < 0:
            last_read[u] = 0

    return values, birth, last_read, nreads, T


def color_tiers_left_edge(values, birth, last_read, assigned_tier: dict[int, int]) -> dict[int, int]:
    """Color intervals within each tier t into (t-1)^2+1 .. t^2 by ascending birth time."""
    addr_assign: dict[int, int] = {}
    max_t = max(assigned_tier.values())
    for t in range(1, max_t + 1):
        members = [v for v in values if assigned_tier[v] == t]
        if not members:
            continue
        members.sort(key=lambda v: (birth[v], last_read[v]))
        cap = 2 * t - 1
        base = (t - 1) * (t - 1) + 1
        free_after = [-2] * cap
        for v in members:
            chosen = -1
            for c in range(cap):
                if free_after[c] <= birth[v]:
                    chosen = c
                    break
            if chosen < 0:
                raise RuntimeError(f"Tier {t} cap {cap} exceeded during left-edge coloring!")
            free_after[chosen] = last_read[v]
            addr_assign[v] = base + chosen
    return addr_assign


def emit_ssa_ir(ssa_ops, out_vids, addr_assign: dict[int, int]) -> str:
    lines = [",".join(str(addr_assign[u]) for u in range(32))]
    for opc, vo, vins in ssa_ops:
        lines.append(f"{opc} {addr_assign[vo]},{','.join(str(addr_assign[v]) for v in vins)}")
    lines.append(",".join(str(addr_assign[vo]) for vo in out_vids))
    return "\n".join(lines) + "\n"


def solve_exact_tier_milp(ssa_ops, out_vids, max_tier: int = 8, time_limit: float = 15.0):
    """Exact HiGHS MILP over per-tier capacities 2*t - 1 (symmetry-free, <0.02s per trace)."""
    values, birth, last_read, nreads, T = compute_ssa_liveness(ssa_ops, out_vids)
    nV = len(values)
    nT = max_tier
    nX = nV * nT

    c = np.zeros(nX, dtype=float)
    for vi, v in enumerate(values):
        for ti in range(nT):
            c[vi * nT + ti] = nreads[v] * (ti + 1)

    n_rows = nV + (T + 1) * nT
    A = lil_matrix((n_rows, nX), dtype=float)
    lb = np.zeros(n_rows, dtype=float)
    ub = np.zeros(n_rows, dtype=float)

    row = 0
    for vi in range(nV):
        for ti in range(nT):
            A[row, vi * nT + ti] = 1.0
        lb[row] = 1.0
        ub[row] = 1.0
        row += 1

    for g in range(T + 1):
        live_vis = [vi for vi, v in enumerate(values) if birth[v] < g <= last_read[v]]
        for ti in range(nT):
            cap = 2 * (ti + 1) - 1
            for vi in live_vis:
                A[row, vi * nT + ti] = 1.0
            lb[row] = 0.0
            ub[row] = float(cap)
            row += 1

    res = milp(
        c=c,
        constraints=LinearConstraint(A.tocsr(), lb, ub),
        bounds=Bounds(0, 1),
        integrality=np.ones(nX),
        options={"mip_rel_gap": 0.0, "time_limit": time_limit},
    )
    if not res.success or res.x is None:
        return None, None

    x = np.rint(res.x).reshape(nV, nT)
    assigned_tier = {}
    for vi, v in enumerate(values):
        ti = int(np.argmax(x[vi]))
        assigned_tier[v] = ti + 1

    addr_assign = color_tiers_left_edge(values, birth, last_read, assigned_tier)
    ir = emit_ssa_ir(ssa_ops, out_vids, addr_assign)
    verified = matmul.score_4x4(ir)
    return verified, ir


def cpsat_banded_reschedule(ssa_ops, out_vids, max_tier: int = 7, band: int = 14, time_limit: float = 3.0):
    """Joint bounded instruction rescheduling + exact 2t-1 AddCumulative allocation in CP-SAT."""
    try:
        from ortools.sat.python import cp_model
    except ImportError:
        return None, None

    T = len(ssa_ops)
    values = list(range(32)) + [vo for _opc, vo, _vins in ssa_ops]
    vo_to_step = {vo: idx for idx, (_opc, vo, _vins) in enumerate(ssa_ops)}

    # Readers of each SSA value
    readers: dict[int, list[int]] = {v: [] for v in values}
    nreads: dict[int, int] = {v: 0 for v in values}
    for idx, (_opc, _vo, vins) in enumerate(ssa_ops):
        for v in vins:
            readers[v].append(idx)
            nreads[v] += 1
    out_set = set(out_vids)
    for vo in out_vids:
        nreads[vo] += 1

    model = cp_model.CpModel()
    pos = [
        model.NewIntVar(max(0, i - band), min(T - 1, i + band), f"pos_{i}")
        for i in range(T)
    ]
    model.AddAllDifferent(pos)
    pos_plus1 = [
        model.NewIntVar(max(1, i - band + 1), min(T, i + band + 1), f"p1_{i}")
        for i in range(T)
    ]
    for i in range(T):
        model.Add(pos_plus1[i] == pos[i] + 1)

    # True RAW data dependencies: producer before consumer
    for idx, (_opc, _vo, vins) in enumerate(ssa_ops):
        for v in vins:
            if v >= 32:
                prod_idx = vo_to_step[v]
                model.Add(pos[prod_idx] < pos[idx])

    # Intervals [start_v, end_v) over gap points tau in 0..T
    starts: dict[int, cp_model.IntVar | int] = {}
    ends: dict[int, cp_model.IntVar | int] = {}
    sizes: dict[int, cp_model.IntVar | int] = {}

    for v in values:
        if v < 32:
            s_var = 0
        else:
            s_var = pos_plus1[vo_to_step[v]]
        starts[v] = s_var

        if v in out_set:
            e_var = T + 1
        elif not readers[v]:
            e_var = 1
        elif len(readers[v]) == 1:
            e_var = pos_plus1[readers[v][0]]
        else:
            e_var = model.NewIntVar(1, T, f"e_{v}")
            model.AddMaxEquality(e_var, [pos_plus1[r_idx] for r_idx in readers[v]])
        ends[v] = e_var

        sz_var = model.NewIntVar(1, T + 1, f"sz_{v}")
        model.Add(sz_var == e_var - s_var)
        sizes[v] = sz_var

    x_vt: dict[tuple[int, int], cp_model.IntVar] = {}
    tier_intervals: dict[int, list] = {t: [] for t in range(1, max_tier + 1)}
    obj_terms = []

    for v in values:
        v_bools = []
        for t in range(1, max_tier + 1):
            b = model.NewBoolVar(f"x_{v}_{t}")
            x_vt[(v, t)] = b
            v_bools.append(b)
            iv = model.NewOptionalIntervalVar(starts[v], sizes[v], ends[v], b, f"iv_{v}_{t}")
            tier_intervals[t].append(iv)
            obj_terms.append(nreads[v] * t * b)
        model.AddExactlyOne(v_bools)

    for t in range(1, max_tier + 1):
        model.AddCumulative(tier_intervals[t], [1] * len(tier_intervals[t]), 2 * t - 1)

    # Warm-start hint: identity schedule pos[i] == i
    for i in range(T):
        model.AddHint(pos[i], i)

    model.Minimize(sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)

    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, None

    order = sorted(range(T), key=lambda i: solver.Value(pos[i]))
    new_ssa_ops = [ssa_ops[i] for i in order]
    return solve_exact_tier_milp(new_ssa_ops, out_vids, max_tier=8)


def main():
    t0 = time.time()
    cand_ir_path = ATTEMPT_DIR / "candidate" / "best_4x4.ir"
    best_667_path = REPO_ROOT / "matmul" / "submissions" / "best_667.ir"

    # Sanity calibrate on best_667.ir
    raw_667 = best_667_path.read_text(encoding="utf-8")
    ssa_667, out_667 = extract_clean_ssa(raw_667)
    sc_667, _ = solve_exact_tier_milp(ssa_667, out_667, max_tier=8)
    print(f"[polish_pool] Sanity check best_667.ir -> exact 2t-1 MILP score = {sc_667}")
    if sc_667 != 667:
        raise RuntimeError(f"Expected 667 on best_667.ir, got {sc_667}")

    current_best_ir = cand_ir_path.read_text(encoding="utf-8")
    current_best_score = matmul.score_4x4(current_best_ir)
    print(f"[polish_pool] Starting candidate/best_4x4.ir score = {current_best_score}")

    pool_files = sorted(WORK_DIR.glob("pool_cand_*.ir"))
    print(f"[polish_pool] Found {len(pool_files)} pool candidate files in {WORK_DIR}")

    milp_results = []
    for pf in pool_files:
        raw = pf.read_text(encoding="utf-8")
        orig_sc = matmul.score_4x4(raw)
        ssa_ops, out_vids = extract_clean_ssa(raw)
        milp_sc, milp_ir = solve_exact_tier_milp(ssa_ops, out_vids, max_tier=8)
        if milp_sc is None:
            continue
        if milp_sc < orig_sc:
            print(f"  [MILP drop!] {pf.name}: {orig_sc} -> {milp_sc}")
        milp_results.append((milp_sc, pf.name, ssa_ops, out_vids, milp_ir))
        if milp_sc < current_best_score:
            current_best_score = milp_sc
            current_best_ir = milp_ir
            if current_best_score < 667:
                cand_ir_path.write_text(current_best_ir, encoding="utf-8")
                print(f"*** [NEW CERTIFIED RECORD via MILP] score = {current_best_score} -> {cand_ir_path} ***")

    milp_results.sort(key=lambda item: item[0])

    # Run bounded CP-SAT AddCumulative rescheduling (max_tier=6 then max_tier=7) on top 10 diverse pool traces
    top_k = milp_results[:10]
    print(f"[polish_pool] Running CP-SAT AddCumulative rescheduling on top {len(top_k)} candidates...")
    for idx, (base_sc, name, ssa_ops, out_vids, _ir) in enumerate(top_k):
        # First probe max_tier=6 (eliminating tier-7 spill!)
        sc6, ir6 = cpsat_banded_reschedule(ssa_ops, out_vids, max_tier=6, band=14, time_limit=2.0)
        if sc6 is not None:
            print(f"  [CP-SAT tier<=6 FEASIBLE!] {name}: {base_sc} -> {sc6}")
            if sc6 < current_best_score:
                current_best_score = sc6
                current_best_ir = ir6
                if current_best_score < 667:
                    cand_ir_path.write_text(current_best_ir, encoding="utf-8")
                    print(f"*** [NEW CERTIFIED RECORD via CP-SAT tier<=6] score = {current_best_score} ***")

        sc7, ir7 = cpsat_banded_reschedule(ssa_ops, out_vids, max_tier=7, band=14, time_limit=2.5)
        if sc7 is not None and sc7 < base_sc:
            print(f"  [CP-SAT tier<=7 drop!] {name}: {base_sc} -> {sc7}")
            if sc7 < current_best_score:
                current_best_score = sc7
                current_best_ir = ir7
                if current_best_score < 667:
                    cand_ir_path.write_text(current_best_ir, encoding="utf-8")
                    print(f"*** [NEW CERTIFIED RECORD via CP-SAT tier<=7] score = {current_best_score} ***")

    dt = time.time() - t0
    final_verify = matmul.score_4x4(cand_ir_path.read_text(encoding="utf-8"))
    print(f"[polish_pool] Done in {dt:.2f}s | Final certified candidate/best_4x4.ir score = {final_verify}")


if __name__ == "__main__":
    main()
