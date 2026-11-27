#!/usr/bin/env python3
"""Wave 4 Lane ub_constructive_pt (Attempt 0015):
Exact 2t-1 HiGHS MILP + 15-Tree Coordinate Sweep + Unison OR-Tools CP-SAT AddCumulative
Window Polisher across the Top 24 Distinct De-Novo Topological Basin Winners.

Strictly polite CPU usage:
  - OMP/BLAS threads = 1
  - ProcessPoolExecutor(max_workers <= 6) with CP-SAT num_search_workers = 1 (<= 6 threads total!)
  - ONLY writes candidate/best_4x4.ir if verified matmul.score_4x4(ir) < 667.
"""
from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import argparse
import heapq
import json
import math
import re
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, vstack

ATTEMPT_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = ATTEMPT_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import matmul  # noqa: E402
from matmul import matmul as mm  # noqa: E402

TIER_CAPS_8 = (1, 3, 5, 7, 9, 11, 13, 15)

ALL_15_TREES: tuple[tuple[tuple[int, int], tuple[int, int], tuple[int, int]], ...] = (
    ((0, 1), (2, 3), (4, 5)),  # 0: (p0+p1) + (p2+p3)  [balanced]
    ((0, 2), (1, 3), (4, 5)),  # 1: (p0+p2) + (p1+p3)  [balanced]
    ((1, 2), (0, 3), (4, 5)),  # 2: (p1+p2) + (p0+p3)  [balanced]
    ((0, 1), (4, 2), (5, 3)),  # 3: (((p0+p1)+p2)+p3)  [standard eager chain]
    ((0, 1), (4, 3), (5, 2)),  # 4
    ((0, 2), (4, 1), (5, 3)),  # 5
    ((0, 2), (4, 3), (5, 1)),  # 6
    ((1, 2), (4, 0), (5, 3)),  # 7
    ((1, 2), (4, 3), (5, 0)),  # 8
    ((0, 3), (4, 1), (5, 2)),  # 9
    ((0, 3), (4, 2), (5, 1)),  # 10
    ((1, 3), (4, 0), (5, 2)),  # 11
    ((1, 3), (4, 2), (5, 0)),  # 12
    ((2, 3), (4, 0), (5, 1)),  # 13
    ((2, 3), (4, 1), (5, 0)),  # 14
)


@dataclass(frozen=True)
class SSAOp:
    code: str
    dest: int
    srcs: tuple[int, ...]


@dataclass
class SSAProgram:
    ops: list[SSAOp]
    outputs: tuple[int, ...]

    def clone(self) -> "SSAProgram":
        return SSAProgram(list(self.ops), tuple(self.outputs))


def parse_ir_to_ssa(ir_text: str) -> tuple[SSAProgram, dict[int, int]]:
    in_addrs, raw_ops, out_addrs = mm._parse(ir_text)
    if len(in_addrs) != 32 or len(set(in_addrs)) != 32:
        raise ValueError("Expected 32 distinct positive input addresses")
    if len(out_addrs) != 16:
        raise ValueError("Expected 16 output addresses")

    mem_ssa: dict[int, int] = {addr: idx for idx, addr in enumerate(in_addrs)}
    phys_of: dict[int, int] = {idx: addr for idx, addr in enumerate(in_addrs)}
    next_id = 32
    ssa_ops: list[SSAOp] = []

    for code, oprs in raw_ops:
        if code == "copy":
            dst_a, src_a = oprs
            srcs = (mem_ssa[src_a],)
        elif code in ("mul", "add", "sub"):
            if len(oprs) == 3:
                dst_a, s1_a, s2_a = oprs
            else:
                dst_a, s2_a = oprs
                s1_a = dst_a
            srcs = (mem_ssa[s1_a], mem_ssa[s2_a])
        else:
            raise ValueError(f"Unsupported opcode: {code}")

        dest_id = next_id
        next_id += 1
        ssa_ops.append(SSAOp(code, dest_id, srcs))
        mem_ssa[dst_a] = dest_id
        phys_of[dest_id] = dst_a

    outputs = tuple(mem_ssa[a] for a in out_addrs)
    return SSAProgram(ssa_ops, outputs), phys_of


def canonicalize_ssa(prog: SSAProgram) -> SSAProgram:
    needed: set[int] = set(prog.outputs)
    kept_rev: list[SSAOp] = []
    for op in reversed(prog.ops):
        if op.dest in needed:
            kept_rev.append(op)
            needed.update(op.srcs)
    kept = list(reversed(kept_rev))

    remap: dict[int, int] = {i: i for i in range(32)}
    for idx, op in enumerate(kept):
        remap[op.dest] = 32 + idx

    new_ops = [
        SSAOp(op.code, remap[op.dest], tuple(remap[s] for s in op.srcs))
        for op in kept
    ]
    new_outs = tuple(remap[o] for o in prog.outputs)
    return SSAProgram(new_ops, new_outs)


def transpose_ssa(prog: SSAProgram) -> SSAProgram:
    in_map: dict[int, int] = {}
    for v in range(16):
        r, k = v // 4, v % 4
        in_map[v] = 16 + 4 * k + r
    for v in range(16, 32):
        b = v - 16
        k, c = b // 4, b % 4
        in_map[v] = 4 * c + k

    new_ops = [
        SSAOp(op.code, op.dest, tuple(in_map.get(s, s) for s in op.srcs))
        for op in prog.ops
    ]
    new_outs = tuple(prog.outputs[4 * j + i] for i in range(4) for j in range(4))
    return canonicalize_ssa(SSAProgram(new_ops, new_outs))


def decompile_semantics(prog: SSAProgram) -> dict[int, tuple]:
    sem: dict[int, tuple] = {}
    for idx in range(16):
        sem[idx] = ("A", idx // 4, idx % 4)
    for idx in range(16, 32):
        b = idx - 16
        sem[idx] = ("B", b // 4, b % 4)

    for op in prog.ops:
        if op.code == "copy":
            sem[op.dest] = sem[op.srcs[0]]
        elif op.code == "mul":
            t0 = sem[op.srcs[0]]
            t1 = sem[op.srcs[1]]
            if t0[0] == "A" and t1[0] == "B" and t0[2] == t1[1]:
                sem[op.dest] = ("C", t0[1] * 4 + t1[2], 1 << t0[2])
            elif t1[0] == "A" and t0[0] == "B" and t1[2] == t0[1]:
                sem[op.dest] = ("C", t1[1] * 4 + t0[2], 1 << t1[2])
            else:
                raise ValueError(f"Non-classical mul operands: {t0}, {t1}")
        elif op.code == "add":
            t0 = sem[op.srcs[0]]
            t1 = sem[op.srcs[1]]
            if t0[0] != "C" or t1[0] != "C" or t0[1] != t1[1] or (t0[2] & t1[2]) != 0:
                raise ValueError(f"Invalid classical add operands: {t0}, {t1}")
            sem[op.dest] = ("C", t0[1], t0[2] | t1[2])
        else:
            raise ValueError(f"Unsupported classical op: {op.code}")

    for c in range(16):
        out_v = prog.outputs[c]
        if out_v < 32 or sem.get(out_v) != ("C", c, 0xF):
            raise ValueError(f"Output {c} invalid semantics: {sem.get(out_v)}")
    return sem


def extract_liveness_and_cliques(prog: SSAProgram):
    M = len(prog.ops)
    nV = 32 + M
    birth = [0] * nV
    end = [1] * 32 + [0] * M
    reads = [0] * nV

    for step, op in enumerate(prog.ops, start=1):
        d = op.dest
        if d != 31 + step:
            raise ValueError("SSAProgram must be canonicalized")
        for s in op.srcs:
            if s >= d:
                raise ValueError("Use before def")
            end[s] = step
            reads[s] += 1
        birth[d] = step
        end[d] = step

    for out_v in prog.outputs:
        end[out_v] = M + 1
        reads[out_v] += 1

    add_at = [[] for _ in range(M + 2)]
    rem_at = [[] for _ in range(M + 3)]
    for v in range(nV):
        if end[v] > birth[v]:
            add_at[birth[v] + 1].append(v)
            rem_at[end[v] + 1].append(v)

    cur_mask = 0
    raw_masks: set[int] = set()
    max_live = 0
    for g in range(1, M + 2):
        for v in add_at[g]:
            cur_mask |= 1 << v
        for v in rem_at[g]:
            cur_mask &= ~(1 << v)
        raw_masks.add(cur_mask)
        bc = cur_mask.bit_count()
        if bc > max_live:
            max_live = bc

    sorted_masks = sorted(raw_masks, key=lambda m: m.bit_count(), reverse=True)
    maximal_masks: list[int] = []
    for m in sorted_masks:
        if not any((m & big) == m for big in maximal_masks):
            maximal_masks.append(m)

    cliques: list[list[int]] = []
    for m in maximal_masks:
        lst = []
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            lst.append(lsb.bit_length() - 1)
            tmp ^= lsb
        cliques.append(lst)

    return nV, birth, end, reads, cliques, max_live


def color_tiers_fast(
    nV: int,
    birth: list[int],
    end: list[int],
    reads: list[int],
    tiers: list[int],
) -> dict[int, int]:
    groups: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    for v in range(nV):
        if end[v] > birth[v]:
            groups[tiers[v]].append((birth[v], end[v], v))

    assignment: dict[int, int] = {}
    for tier, ivs in groups.items():
        lo = (tier - 1) ** 2 + 1
        hi = tier ** 2
        free = list(range(lo, hi + 1))
        heapq.heapify(free)
        active: list[tuple[int, int]] = []
        ivs.sort(key=lambda x: (x[0], x[1], x[2]))
        for s, e, v in ivs:
            while active and active[0][0] <= s:
                _, freed_addr = heapq.heappop(active)
                heapq.heappush(free, freed_addr)
            if not free:
                raise RuntimeError(f"Tier {tier} capacity exceeded at step {s}")
            addr = heapq.heappop(free)
            assignment[v] = addr
            heapq.heappush(active, (e, addr))

    fresh = max(assignment.values(), default=0) + 1
    for v in range(nV):
        if v not in assignment:
            assignment[v] = fresh
            fresh += 1
    return assignment


def emit_ir_from_ssa(prog: SSAProgram, assignment: dict[int, int]) -> str:
    in_line = ",".join(str(assignment[i]) for i in range(32))
    body = [
        f"{op.code} {assignment[op.dest]},"
        + ",".join(str(assignment[s]) for s in op.srcs)
        for op in prog.ops
    ]
    out_line = ",".join(str(assignment[o]) for o in prog.outputs)
    return "\n".join([in_line, *body, out_line]) + "\n"


def verify_and_score_ir(ir_text: str) -> int:
    in_addrs, ops, out_addrs = mm._parse(ir_text)
    if len(in_addrs) != 32 or len(set(in_addrs)) != 32 or any(a < 1 for a in in_addrs):
        raise ValueError("Invalid input addresses")
    if len(out_addrs) != 16 or len(set(out_addrs)) != 16 or any(a < 1 for a in out_addrs):
        raise ValueError("Invalid output addresses")
    written = {oprs[0] for _, oprs in ops}
    if not all(a in written for a in out_addrs):
        raise ValueError("Some output address was never written by an instruction")
    return int(matmul.score_4x4(ir_text))


def solve_tier_exact(
    prog: SSAProgram,
    cutoff: Optional[int] = None,
    max_tier: int = 7,
    need_assignment: bool = True,
    time_limit: float = 0.55,
) -> tuple[Optional[dict[int, int]], int, bool, Optional[list[int]]]:
    nV, birth, end, reads, cliques, max_live = extract_liveness_and_cliques(prog)
    if max_live > max_tier * max_tier:
        if max_tier == 6:
            return None, 10**9, False, None
        max_tier = 8
    caps = TIER_CAPS_8[:max_tier]
    nT = max_tier
    nX = nV * nT

    tier_costs = np.arange(1, nT + 1, dtype=np.float64)
    reads_arr = np.asarray(reads, dtype=np.float64)
    c = (reads_arr[:, None] * tier_costs[None, :]).ravel()

    eq_rows = np.repeat(np.arange(nV, dtype=np.int32), nT)
    eq_cols = np.arange(nX, dtype=np.int32)
    eq_data = np.ones(nX, dtype=np.float64)
    A_eq = coo_matrix((eq_data, (eq_rows, eq_cols)), shape=(nV, nX)).tocsc()
    b_eq = np.ones(nV, dtype=np.float64)

    ub_r_list: list[np.ndarray] = []
    ub_c_list: list[np.ndarray] = []
    b_ub_vals: list[float] = []
    row_idx = 0
    for clq in cliques:
        clq_len = len(clq)
        clq_base = np.asarray(clq, dtype=np.int32) * nT
        for ti in range(nT):
            cap = caps[ti]
            if clq_len > cap:
                ub_r_list.append(np.full(clq_len, row_idx, dtype=np.int32))
                ub_c_list.append(clq_base + ti)
                b_ub_vals.append(float(cap))
                row_idx += 1

    if row_idx > 0:
        ub_rows = np.concatenate(ub_r_list)
        ub_cols = np.concatenate(ub_c_list)
        ub_data = np.ones(len(ub_rows), dtype=np.float64)
        A_ub = coo_matrix((ub_data, (ub_rows, ub_cols)), shape=(row_idx, nX)).tocsc()
        b_ub = np.asarray(b_ub_vals, dtype=np.float64)
    else:
        A_ub = None
        b_ub = None

    res_lp = linprog(
        c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs"
    )
    if not res_lp.success or res_lp.x is None:
        return None, 10**9, False, None

    lp_lb = int(math.ceil(float(res_lp.fun) - 1e-7))
    if cutoff is not None and lp_lb >= cutoff:
        return None, lp_lb, False, None

    x_lp = res_lp.x
    if float(np.max(np.abs(x_lp - np.rint(x_lp)))) <= 1e-6:
        x_mat = np.rint(x_lp).reshape(nV, nT)
        tiers = [int(np.argmax(x_mat[v])) + 1 for v in range(nV)]
        exact_cost = sum(reads[v] * tiers[v] for v in range(nV))
        if cutoff is not None and exact_cost >= cutoff:
            return None, exact_cost, True, tiers
        assign = color_tiers_fast(nV, birth, end, reads, tiers) if need_assignment else None
        return assign, exact_cost, True, tiers

    if A_ub is not None:
        A_all = vstack([A_eq, A_ub], format="csc")
        lb_all = np.concatenate([b_eq, np.zeros(row_idx, dtype=np.float64)])
        ub_all = np.concatenate([b_eq, b_ub])
    else:
        A_all = A_eq
        lb_all = b_eq
        ub_all = b_eq

    res_mip = milp(
        c=c,
        integrality=np.ones(nX, dtype=np.int8),
        bounds=Bounds(0.0, 1.0),
        constraints=LinearConstraint(A_all, lb_all, ub_all),
        options={"mip_rel_gap": 0.0, "time_limit": float(time_limit)},
    )
    if res_mip.x is None or not np.all(np.isfinite(res_mip.x)):
        return None, 10**9, False, None

    x_rounded = np.rint(res_mip.x)
    if float(np.max(np.abs(res_mip.x - x_rounded))) > 1e-4:
        return None, 10**9, False, None

    x_mat = x_rounded.reshape(nV, nT)
    if not np.all(x_mat.sum(axis=1) == 1):
        return None, 10**9, False, None

    tiers = [int(np.argmax(x_mat[v])) + 1 for v in range(nV)]
    for clq in cliques:
        if len(clq) > 1:
            cnts = [0] * (nT + 1)
            for v in clq:
                tv = tiers[v]
                if tv < 1 or tv > nT:
                    return None, 10**9, False, None
                cnts[tv] += 1
                if cnts[tv] > caps[tv - 1]:
                    return None, 10**9, False, None

    exact_cost = sum(reads[v] * tiers[v] for v in range(nV))
    is_opt = bool(res_mip.success)
    if cutoff is not None and exact_cost >= cutoff:
        return None, exact_cost, is_opt, tiers
    try:
        assign = color_tiers_fast(nV, birth, end, reads, tiers) if need_assignment else None
    except RuntimeError:
        return None, 10**9, False, None
    return assign, exact_cost, is_opt, tiers


def rebuild_single_cell_tree(prog: SSAProgram, cell_c: int, tree_id: int) -> SSAProgram:
    sem = decompile_semantics(prog)
    base_ops: list[SSAOp] = []
    prods: list[tuple[int, int]] = []
    for op in prog.ops:
        tag = sem[op.dest]
        if tag[0] == "C" and tag[1] == cell_c:
            if op.code == "mul":
                pos = len(base_ops)
                base_ops.append(op)
                prods.append((pos, op.dest))
        else:
            base_ops.append(op)

    if len(prods) != 4:
        return prog

    next_id = max((op.dest for op in base_ops), default=31) + 1
    slot_val = [pv for _, pv in prods] + [0, 0, 0]
    slot_avail = [pp for pp, _ in prods] + [0, 0, 0]
    slot_sub = [0] * 7
    inserts_after: dict[int, list[tuple[int, SSAOp]]] = defaultdict(list)

    for step_idx, (ia, ib) in enumerate(ALL_15_TREES[tree_id]):
        dst_slot = 4 + step_idx
        va, vb = slot_val[ia], slot_val[ib]
        anchor = max(slot_avail[ia], slot_avail[ib])
        sub = 1 + max(
            slot_sub[ia] if slot_avail[ia] == anchor else 0,
            slot_sub[ib] if slot_avail[ib] == anchor else 0,
        )
        nid = next_id
        next_id += 1
        slot_val[dst_slot] = nid
        slot_avail[dst_slot] = anchor
        slot_sub[dst_slot] = sub
        inserts_after[anchor].append((sub, SSAOp("add", nid, (va, vb))))

    new_outputs = list(prog.outputs)
    new_outputs[cell_c] = slot_val[6]
    merged_ops: list[SSAOp] = []
    for idx, op in enumerate(base_ops):
        merged_ops.append(op)
        if idx in inserts_after:
            for _, add_op in sorted(inserts_after[idx], key=lambda x: x[0]):
                merged_ops.append(add_op)
    return canonicalize_ssa(SSAProgram(merged_ops, tuple(new_outputs)))


def cpsat_joint_window_polish(
    prog: SSAProgram,
    band: int = 14,
    max_tier: int = 7,
    time_limit: float = 3.2,
    init_tiers: Optional[list[int]] = None,
) -> tuple[Optional[SSAProgram], Optional[dict[int, int]], int]:
    from ortools.sat.python import cp_model

    prog = canonicalize_ssa(prog)
    M = len(prog.ops)
    nV = 32 + M
    reads = [0] * nV
    readers_of: list[list[int]] = [[] for _ in range(nV)]

    for op_idx, op in enumerate(prog.ops):
        for s in op.srcs:
            reads[s] += 1
            readers_of[s].append(op_idx)
    out_set = set(prog.outputs)
    for o in prog.outputs:
        reads[o] += 1

    model = cp_model.CpModel()
    pos = [
        model.NewIntVar(max(1, i + 1 - band), min(M, i + 1 + band), f"pos_{i}")
        for i in range(M)
    ]
    model.AddAllDifferent(pos)

    for cons_idx, op in enumerate(prog.ops):
        for s in op.srcs:
            if s >= 32:
                model.Add(pos[s - 32] + 1 <= pos[cons_idx])

    birth_vars = [0] * 32 + pos
    end_vars = []
    span_vars = []
    for v in range(nV):
        if v in out_set:
            ev = M + 1
        else:
            r_ops = readers_of[v]
            if len(r_ops) == 0:
                ev = 1
            elif len(r_ops) == 1:
                ev = pos[r_ops[0]]
            else:
                ev = model.NewIntVar(1, M, f"end_{v}")
                model.AddMaxEquality(ev, [pos[j] for j in r_ops])
        end_vars.append(ev)
        sv = model.NewIntVar(1, M + 1, f"span_{v}")
        model.Add(sv == ev - birth_vars[v])
        span_vars.append(sv)

    caps = TIER_CAPS_8[:max_tier]
    x = [[model.NewBoolVar(f"x_{v}_{ti}") for ti in range(max_tier)] for v in range(nV)]
    for v in range(nV):
        model.AddExactlyOne(x[v])

    for ti in range(max_tier):
        ivs = [
            model.NewOptionalIntervalVar(
                birth_vars[v], span_vars[v], end_vars[v], x[v][ti], f"iv_{v}_{ti}"
            )
            for v in range(nV)
        ]
        model.AddCumulative(ivs, [1] * nV, caps[ti])

    obj_terms = [
        reads[v] * (ti + 1) * x[v][ti]
        for v in range(nV)
        for ti in range(max_tier)
    ]
    model.Minimize(sum(obj_terms))

    for i in range(M):
        model.AddHint(pos[i], i + 1)
    if init_tiers is not None and len(init_tiers) == nV and all(1 <= t <= max_tier for t in init_tiers):
        for v in range(nV):
            for ti in range(max_tier):
                model.AddHint(x[v][ti], 1 if init_tiers[v] == ti + 1 else 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = 1  # Strictly 1 thread per process!
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, None, 10**9

    order = sorted(range(M), key=lambda i: solver.Value(pos[i]))
    new_ops = [prog.ops[i] for i in order]
    reordered = canonicalize_ssa(SSAProgram(new_ops, prog.outputs))

    cp_assign: Optional[dict[int, int]] = None
    cp_sc = 10**9
    if len(reordered.ops) == M:
        cp_tiers = [0] * nV
        for u in range(32):
            cp_tiers[u] = next(ti + 1 for ti in range(max_tier) if solver.Value(x[u][ti]))
        for new_idx, old_idx in enumerate(order):
            old_v = 32 + old_idx
            cp_tiers[32 + new_idx] = next(
                ti + 1 for ti in range(max_tier) if solver.Value(x[old_v][ti])
            )
        try:
            nV_r, birth_r, end_r, reads_r, _, _ = extract_liveness_and_cliques(reordered)
            cp_assign = color_tiers_fast(nV_r, birth_r, end_r, reads_r, cp_tiers)
            cp_sc = sum(reads_r[v] * cp_tiers[v] for v in range(nV_r))
        except Exception:
            cp_assign = None
            cp_sc = 10**9

    assign, exact_sc, _, _ = solve_tier_exact(
        reordered, max_tier=max(7, max_tier), need_assignment=True, time_limit=0.6
    )
    if cp_assign is not None and (assign is None or cp_sc <= exact_sc):
        return reordered, cp_assign, cp_sc
    return reordered, assign, exact_sc


def _extract_family_from_name(fname: str) -> str:
    m = re.match(r"basin_\d+_(fam_[a-z0-9_]+)_sc\d+", fname)
    return m.group(1) if m else "unknown"


def polish_one_basin_worker(args: tuple[str, str, int, float]) -> dict:
    fname, ir_text, band, cp_tl = args
    t0 = time.perf_counter()
    pt_sc = verify_and_score_ir(ir_text)
    fam = _extract_family_from_name(fname)

    ssa_raw, _ = parse_ir_to_ssa(ir_text)
    best_prog = canonicalize_ssa(ssa_raw)
    best_ir = ir_text
    best_sc = pt_sc
    best_tiers: Optional[list[int]] = None

    # 1. Exact 2t-1 HiGHS MILP on primal & transpose SSA
    for cand_prog, tag in ((best_prog, "milp"), (transpose_ssa(best_prog), "milp_T")):
        assign, sc, _, tiers = solve_tier_exact(cand_prog, max_tier=7, need_assignment=True, time_limit=0.6)
        if assign is not None and sc <= best_sc:
            cand_ir = emit_ir_from_ssa(cand_prog, assign)
            ver = verify_and_score_ir(cand_ir)
            if ver <= best_sc:
                best_sc = ver
                best_prog = cand_prog
                best_ir = cand_ir
                best_tiers = tiers

    milp_sc = best_sc

    # 2. Coordinate reduction-tree sweep ((2+2) balanced trees 0,1,2 + chain trees 3,9,13)
    for c in range(16):
        for tid in (0, 1, 2, 3, 9, 13):
            try:
                t_prog = rebuild_single_cell_tree(best_prog, c, tid)
            except Exception:
                continue
            assign, sc, _, tiers = solve_tier_exact(
                t_prog, cutoff=best_sc, max_tier=7, need_assignment=True, time_limit=0.30
            )
            if assign is not None and sc < best_sc:
                cand_ir = emit_ir_from_ssa(t_prog, assign)
                ver = verify_and_score_ir(cand_ir)
                if ver < best_sc:
                    best_sc = ver
                    best_prog = t_prog
                    best_ir = cand_ir
                    best_tiers = tiers

    tree_sc = best_sc

    # 3. Unison CP-SAT window rescheduling + AddCumulative (max_tier=6 zero-Tier7-spill, then max_tier=7)
    for mt in (6, 7):
        re_prog, re_assign, re_sc = cpsat_joint_window_polish(
            best_prog,
            band=band,
            max_tier=mt,
            time_limit=cp_tl,
            init_tiers=(best_tiers if mt == 7 else None),
        )
        if re_prog is not None and re_assign is not None and re_sc < best_sc:
            cand_ir = emit_ir_from_ssa(re_prog, re_assign)
            ver = verify_and_score_ir(cand_ir)
            if ver < best_sc:
                best_sc = ver
                best_prog = re_prog
                best_ir = cand_ir
                _, _, _, best_tiers = solve_tier_exact(best_prog, max_tier=7, need_assignment=False, time_limit=0.35)

    dt = time.perf_counter() - t0
    return {
        "file": fname,
        "family": fam,
        "pt_score": pt_sc,
        "milp_score": milp_sc,
        "tree_milp_score": tree_sc,
        "polished_score": best_sc,
        "gain": pt_sc - best_sc,
        "elapsed_s": round(dt, 3),
        "best_ir": best_ir,
    }


def deep_wide_band_worker(args: tuple[str, str, int, float]) -> dict:
    fname, ir_text, band, cp_tl = args
    t0 = time.perf_counter()
    start_sc = verify_and_score_ir(ir_text)
    ssa_raw, _ = parse_ir_to_ssa(ir_text)
    prog = canonicalize_ssa(ssa_raw)
    _, _, _, init_tiers = solve_tier_exact(prog, max_tier=7, need_assignment=False, time_limit=0.4)

    best_sc = start_sc
    best_ir = ir_text
    re_prog, re_assign, re_sc = cpsat_joint_window_polish(
        prog, band=band, max_tier=7, time_limit=cp_tl, init_tiers=init_tiers
    )
    if re_prog is not None and re_assign is not None and re_sc < best_sc:
        cand_ir = emit_ir_from_ssa(re_prog, re_assign)
        ver = verify_and_score_ir(cand_ir)
        if ver < best_sc:
            best_sc = ver
            best_ir = cand_ir

    return {
        "file": fname,
        "start_score": start_sc,
        "deep_score": best_sc,
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "best_ir": best_ir,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pool-dir", type=Path, default=ATTEMPT_DIR / "work" / "pt_basins")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--band", type=int, default=14)
    ap.add_argument("--cpsat-seconds", type=float, default=2.8)
    ap.add_argument("--deep-seconds", type=float, default=4.5)
    ap.add_argument("--out-json", type=Path, default=ATTEMPT_DIR / "work" / "polish_summary.json")
    args = ap.parse_args()

    workers = max(1, min(6, int(args.workers)))
    ir_files = sorted(args.pool_dir.glob("*.ir"))[:24]
    if not ir_files:
        print(f"[polish_basins] ERROR: No .ir files found in {args.pool_dir}", file=sys.stderr)
        return 1

    print(
        f"[polish_basins] Polishing {len(ir_files)} distinct de-novo basins "
        f"(workers={workers}, band={args.band}, cpsat_tl={args.cpsat_seconds}s)...",
        flush=True,
    )
    t_start = time.perf_counter()

    tasks = [
        (p.name, p.read_text(), int(args.band), float(args.cpsat_seconds))
        for p in ir_files
    ]
    results: list[dict] = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(polish_one_basin_worker, t) for t in tasks]
        for fut in as_completed(futs):
            res = fut.result()
            results.append(res)
            print(
                f"  [Stage1] {res['file']}: PT={res['pt_score']} -> MILP={res['milp_score']} "
                f"-> Tree={res['tree_milp_score']} -> CPSAT={res['polished_score']} "
                f"(gain={res['gain']:+d}, {res['elapsed_s']:.2f}s)",
                flush=True,
            )

    results.sort(key=lambda r: (r["polished_score"], r["pt_score"], r["file"]))

    # Stage 2: Deep wide-band (band=24) Unison CP-SAT on top 6 distinct polished basins
    if args.deep_seconds > 0.1:
        top6 = results[: min(6, len(results))]
        print(
            f"[polish_basins] Stage 2 wide-band=24 CP-SAT ({args.deep_seconds}s) on top {len(top6)} basins...",
            flush=True,
        )
        deep_tasks = [(r["file"], r["best_ir"], 24, float(args.deep_seconds)) for r in top6]
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = {ex.submit(deep_wide_band_worker, dt): idx for idx, dt in enumerate(deep_tasks)}
            for fut in as_completed(futs):
                idx = futs[fut]
                dres = fut.result()
                if dres["deep_score"] < results[idx]["polished_score"]:
                    print(
                        f"  [Stage2 IMPROVED] {dres['file']}: {results[idx]['polished_score']} -> {dres['deep_score']}!",
                        flush=True,
                    )
                    results[idx]["polished_score"] = dres["deep_score"]
                    results[idx]["gain"] = results[idx]["pt_score"] - dres["deep_score"]
                    results[idx]["best_ir"] = dres["best_ir"]

    results.sort(key=lambda r: (r["polished_score"], r["pt_score"], r["file"]))
    best_overall = results[0]
    best_ir_text = best_overall["best_ir"]
    verified_best = verify_and_score_ir(best_ir_text)
    assert verified_best == best_overall["polished_score"]

    # Always write best de-novo verified IR inside work/ for audit
    best_denovo_path = ATTEMPT_DIR / "work" / "best_denovo_verified.ir"
    best_denovo_path.write_text(best_ir_text)

    # STRICT RULE: ONLY overwrite candidate/best_4x4.ir if verified_best < 667!
    promoted_candidate = False
    if verified_best < 667:
        cand_path = ATTEMPT_DIR / "candidate" / "best_4x4.ir"
        tmp_path = ATTEMPT_DIR / "candidate" / "best_4x4.ir.tmp"
        tmp_path.write_text(best_ir_text)
        tmp_path.replace(cand_path)
        assert verify_and_score_ir(cand_path.read_text()) == verified_best
        promoted_candidate = True
        print(f"\n*** [BREAKTHROUGH < 667!] Promoted candidate/best_4x4.ir with verified score = {verified_best}! ***\n", flush=True)

    fam_best: dict[str, dict[str, int]] = {}
    for r in results:
        fn = r["family"]
        if fn not in fam_best:
            fam_best[fn] = {"pt_best": r["pt_score"], "polished_best": r["polished_score"], "count": 0}
        fam_best[fn]["pt_best"] = min(fam_best[fn]["pt_best"], r["pt_score"])
        fam_best[fn]["polished_best"] = min(fam_best[fn]["polished_best"], r["polished_score"])
        fam_best[fn]["count"] += 1

    clean_records = [{k: v for k, v in r.items() if k != "best_ir"} for r in results]
    total_dt = round(time.perf_counter() - t_start, 3)
    summary = {
        "wall_seconds": total_dt,
        "workers": workers,
        "basins_polished": len(results),
        "best_denovo_polished_score": verified_best,
        "best_denovo_family": best_overall["family"],
        "best_denovo_file": best_overall["file"],
        "promoted_candidate_lt_667": promoted_candidate,
        "family_bests": fam_best,
        "basins": clean_records,
    }
    args.out_json.write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"\n[polish_basins DONE in {total_dt:.2f}s] best_denovo_polished={verified_best} "
        f"(family={best_overall['family']}) | family_bests={fam_best}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
