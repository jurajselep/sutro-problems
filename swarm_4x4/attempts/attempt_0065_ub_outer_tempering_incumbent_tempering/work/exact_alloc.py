#!/usr/bin/env python3
"""Exact SSA representation, 2t-1 per-tier LP/MILP coloring, 15-tree rewrites,
transpose duality, and single-thread-per-worker OR-Tools CP-SAT Unison window
rescheduling for 4x4 matrix multiplication.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import heapq
import math
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, vstack

REPO_ROOT = Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import matmul  # noqa: E402
from matmul import matmul as mm  # noqa: E402

TIER_CAPS_8 = (1, 3, 5, 7, 9, 11, 13, 15)


def addr_cost(addr: int) -> int:
    return math.isqrt(int(addr) - 1) + 1


@dataclass(frozen=True)
class SSAOp:
    code: str
    dest: int
    srcs: tuple[int, ...]


@dataclass
class SSAProgram:
    ops: list[SSAOp]
    outputs: tuple[int, ...]  # length 16, SSA value IDs for C[0,0..3,3]

    def clone(self) -> "SSAProgram":
        return SSAProgram(list(self.ops), tuple(self.outputs))


def parse_ir_to_ssa(ir_text: str) -> tuple[SSAProgram, dict[int, int]]:
    """Parse physical-address IR into canonical SSAProgram + original address map."""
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
    """Eliminate unread ops and renumber SSA destinations sequentially 32..31+M."""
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
    """Apply exact matrix transpose duality C = A*B <-> C^T = B^T * A^T.

    Swaps the roles of A (row-grouped) and B (column-grouped) in SSA liveness!
    """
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
    """Compute exact classical semantic tags for every SSA value.

    Tags:
      - ("A", i, k) for input A[i,k] and any copy chain thereof
      - ("B", k, j) for input B[k,j] and any copy chain thereof
      - ("C", c, mask) for partial/full sum of output c = i*4+j over 4-bit k-mask
    """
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

    if len(prog.outputs) != 16:
        raise ValueError("Expected 16 outputs")
    for c in range(16):
        out_v = prog.outputs[c]
        if out_v < 32 or sem.get(out_v) != ("C", c, 0xF):
            raise ValueError(f"Output {c} has invalid semantics: {sem.get(out_v)}")
    return sem


def verify_classical_ssa(prog: SSAProgram) -> bool:
    try:
        decompile_semantics(prog)
        return True
    except Exception:
        return False


def extract_liveness_and_cliques(prog: SSAProgram):
    """Extract half-open intervals [birth, end), read counts, and maximal cliques."""
    M = len(prog.ops)
    nV = 32 + M
    birth = [0] * nV
    end = [1] * 32 + [0] * M
    reads = [0] * nV

    for step, op in enumerate(prog.ops, start=1):
        d = op.dest
        if d != 31 + step:
            raise ValueError("SSAProgram must be canonicalized before liveness extraction")
        for s in op.srcs:
            if s >= d:
                raise ValueError(f"Value {s} read before definition at step {step}")
            end[s] = step
            reads[s] += 1
        birth[d] = step
        end[d] = step

    for out_v in prog.outputs:
        end[out_v] = M + 1
        reads[out_v] += 1

    # Build live bitmasks across gaps g = 1 .. M + 1
    # Value v is live at gap g iff birth[v] < g <= end[v].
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

    # Filter out dominated subsets: keep only maximal live cliques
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
    """Exact left-edge birth-order interval coloring within each cost tier."""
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
    """Full local check: Gate 1 symbolic score_4x4 + Gate 3 distinctness & written outputs."""
    in_addrs, ops, out_addrs = mm._parse(ir_text)
    if len(in_addrs) != 32 or len(set(in_addrs)) != 32 or any(a < 1 for a in in_addrs):
        raise ValueError("Invalid input addresses")
    if len(out_addrs) != 16 or len(set(out_addrs)) != 16 or any(a < 1 for a in out_addrs):
        raise ValueError("Invalid output addresses")
    written = {oprs[0] for _, oprs in ops}
    if not all(a in written for a in out_addrs):
        raise ValueError("Some output address was never written by an instruction")
    return matmul.score_4x4(ir_text)


def solve_tier_exact(
    prog: SSAProgram,
    cutoff: Optional[int] = None,
    max_tier: int = 7,
    need_assignment: bool = True,
    time_limit: float = 0.35,
) -> tuple[Optional[dict[int, int]], int, bool]:
    """Two-stage exact 2t-1 per-tier allocator (HiGHS LP lower bound + MILP fallback).

    Returns (assignment_or_None, exact_or_lb_score, is_exact).
    If time_limit is hit before optimality proof, still extracts and verifies any
    incumbent integer solution in res_mip.x!
    """
    nV, birth, end, reads, cliques, max_live = extract_liveness_and_cliques(prog)
    if max_live > max_tier * max_tier:
        if max_tier == 6:
            return None, 10**9, False
        max_tier = 8
    caps = TIER_CAPS_8[:max_tier]
    nT = max_tier
    nX = nV * nT

    tier_costs = np.arange(1, nT + 1, dtype=np.float64)
    reads_arr = np.asarray(reads, dtype=np.float64)
    c = (reads_arr[:, None] * tier_costs[None, :]).ravel()

    # Equality rows: sum_ti x[v, ti] == 1 for each v
    eq_rows = np.repeat(np.arange(nV, dtype=np.int32), nT)
    eq_cols = np.arange(nX, dtype=np.int32)
    eq_data = np.ones(nX, dtype=np.float64)
    A_eq = coo_matrix((eq_data, (eq_rows, eq_cols)), shape=(nV, nX)).tocsc()
    b_eq = np.ones(nV, dtype=np.float64)

    # Inequality rows: for each maximal clique and each tier ti with len(clique) > caps[ti]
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

    # Stage 1: Exact continuous LP relaxation
    res_lp = linprog(
        c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
    )
    if not res_lp.success or res_lp.x is None:
        return None, 10**9, False

    lp_lb = int(math.ceil(float(res_lp.fun) - 1e-7))
    if cutoff is not None and lp_lb >= cutoff:
        return None, lp_lb, False

    x_lp = res_lp.x
    if float(np.max(np.abs(x_lp - np.rint(x_lp)))) <= 1e-6:
        x_mat = np.rint(x_lp).reshape(nV, nT)
        tiers = [int(np.argmax(x_mat[v])) + 1 for v in range(nV)]
        exact_cost = sum(reads[v] * tiers[v] for v in range(nV))
        if cutoff is not None and exact_cost >= cutoff:
            return None, exact_cost, True
        assign = color_tiers_fast(nV, birth, end, reads, tiers) if need_assignment else None
        return assign, exact_cost, True

    # Stage 2: Exact integer MILP (with fast time_limit=0.35s & incumbent extraction)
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
        return None, 10**9, False

    x_rounded = np.rint(res_mip.x)
    if float(np.max(np.abs(res_mip.x - x_rounded))) > 1e-4:
        return None, 10**9, False

    x_mat = x_rounded.reshape(nV, nT)
    if not np.all(x_mat.sum(axis=1) == 1):
        return None, 10**9, False

    tiers = [int(np.argmax(x_mat[v])) + 1 for v in range(nV)]
    for clq in cliques:
        if len(clq) > 1:
            cnts = [0] * (nT + 1)
            for v in clq:
                tv = tiers[v]
                if tv < 1 or tv > nT:
                    return None, 10**9, False
                cnts[tv] += 1
                if cnts[tv] > caps[tv - 1]:
                    return None, 10**9, False

    exact_cost = sum(reads[v] * tiers[v] for v in range(nV))
    is_opt = bool(res_mip.success)
    if cutoff is not None and exact_cost >= cutoff:
        return None, exact_cost, is_opt
    try:
        assign = color_tiers_fast(nV, birth, end, reads, tiers) if need_assignment else None
    except RuntimeError:
        return None, 10**9, False
    return assign, exact_cost, is_opt


# ---------------------------------------------------------------------------
# All 15 Associative Binary Reduction Trees on 4 Products (0, 1, 2, 3)
# ---------------------------------------------------------------------------

ALL_15_TREES: tuple[tuple[tuple[int, int], tuple[int, int], tuple[int, int]], ...] = (
    # 3 Balanced (2+2) trees:
    ((0, 1), (2, 3), (4, 5)),  # 0: (p0+p1) + (p2+p3)
    ((0, 2), (1, 3), (4, 5)),  # 1: (p0+p2) + (p1+p3)
    ((1, 2), (0, 3), (4, 5)),  # 2: (p1+p2) + (p0+p3)
    # 12 Chain trees:
    ((0, 1), (4, 2), (5, 3)),  # 3: (((p0+p1)+p2)+p3)  [standard eager chain]
    ((0, 1), (4, 3), (5, 2)),  # 4: (((p0+p1)+p3)+p2)
    ((0, 2), (4, 1), (5, 3)),  # 5: (((p0+p2)+p1)+p3)
    ((0, 2), (4, 3), (5, 1)),  # 6: (((p0+p2)+p3)+p1)
    ((1, 2), (4, 0), (5, 3)),  # 7: (((p1+p2)+p0)+p3)
    ((1, 2), (4, 3), (5, 0)),  # 8: (((p1+p2)+p3)+p0)
    ((0, 3), (4, 1), (5, 2)),  # 9: (((p0+p3)+p1)+p2)  [late-burst O[3,0] in best_667]
    ((0, 3), (4, 2), (5, 1)),  # 10: (((p0+p3)+p2)+p1)
    ((1, 3), (4, 0), (5, 2)),  # 11: (((p1+p3)+p0)+p2)
    ((1, 3), (4, 2), (5, 0)),  # 12: (((p1+p3)+p2)+p0)
    ((2, 3), (4, 0), (5, 1)),  # 13: (((p2+p3)+p0)+p1)
    ((2, 3), (4, 1), (5, 0)),  # 14: (((p2+p3)+p1)+p0)
)


def rebuild_reduction_trees(
    prog: SSAProgram,
    tree_choice: dict[int, tuple[int, int, int, int]],
) -> SSAProgram:
    """Rewrite reduction trees for specified outputs c -> (tree_id, d0, d1, d2)."""
    if not tree_choice:
        return prog.clone()

    sem = decompile_semantics(prog)
    target_cs = set(tree_choice.keys())

    base_ops: list[SSAOp] = []
    prod_by_c: dict[int, list[tuple[int, int]]] = defaultdict(list)

    for op in prog.ops:
        tag = sem[op.dest]
        if tag[0] == "C" and tag[1] in target_cs:
            c = tag[1]
            if op.code == "mul":
                pos = len(base_ops)
                base_ops.append(op)
                prod_by_c[c].append((pos, op.dest))
        else:
            base_ops.append(op)

    next_id = max((op.dest for op in base_ops), default=31) + 1
    new_outputs = list(prog.outputs)
    inserts_after: dict[int, list[tuple[int, SSAOp]]] = defaultdict(list)

    for c in sorted(target_cs):
        prods = sorted(prod_by_c[c], key=lambda x: x[0])
        if len(prods) != 4:
            raise ValueError(f"Expected 4 products for output {c}, got {len(prods)}")
        tree_id, d0, d1, d2 = tree_choice[c]
        delays = (d0, d1, d2)
        spec = ALL_15_TREES[tree_id]

        slot_val = [p_val for _, p_val in prods] + [0, 0, 0]
        slot_avail = [p_pos for p_pos, _ in prods] + [0, 0, 0]
        slot_sub = [0, 0, 0, 0, 0, 0, 0]

        for step_idx, ((ia, ib), delay) in enumerate(zip(spec, delays)):
            dst_slot = 4 + step_idx
            va, vb = slot_val[ia], slot_val[ib]
            earliest = max(slot_avail[ia], slot_avail[ib])
            anchor = min(len(base_ops) - 1, earliest + max(0, delay))
            sub = 1 + max(
                slot_sub[ia] if slot_avail[ia] == anchor else 0,
                slot_sub[ib] if slot_avail[ib] == anchor else 0,
            )
            nid = next_id
            next_id += 1
            slot_val[dst_slot] = nid
            slot_avail[dst_slot] = anchor
            slot_sub[dst_slot] = sub
            inserts_after[anchor].append((sub * 16 + c, SSAOp("add", nid, (va, vb))))

        new_outputs[c] = slot_val[6]

    merged_ops: list[SSAOp] = []
    for idx, op in enumerate(base_ops):
        merged_ops.append(op)
        if idx in inserts_after:
            for _, add_op in sorted(inserts_after[idx], key=lambda x: x[0]):
                merged_ops.append(add_op)

    return canonicalize_ssa(SSAProgram(merged_ops, tuple(new_outputs)))


# ---------------------------------------------------------------------------
# OR-Tools CP-SAT Unison Joint Topological Rescheduling + Exact 2t-1 Coloring
# ---------------------------------------------------------------------------

def cpsat_joint_window_polish(
    prog: SSAProgram,
    band: int = 12,
    max_tier: int = 6,
    time_limit: float = 3.5,
    init_tiers: Optional[list[int]] = None,
) -> tuple[Optional[SSAProgram], Optional[dict[int, int]], int]:
    """Jointly reorder instructions within +-band and assign 2t-1 tiers via AddCumulative.

    CRITICAL: Uses num_search_workers = 1 so multiprocessing pools never explode threads!
    """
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
                prod_idx = s - 32
                model.Add(pos[prod_idx] + 1 <= pos[cons_idx])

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
    if init_tiers is not None and all(1 <= t <= max_tier for t in init_tiers):
        for v in range(nV):
            for ti in range(max_tier):
                model.AddHint(x[v][ti], 1 if init_tiers[v] == ti + 1 else 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = 1
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, None, 10**9

    order = sorted(range(M), key=lambda i: solver.Value(pos[i]))
    new_ops = [prog.ops[i] for i in order]
    reordered = canonicalize_ssa(SSAProgram(new_ops, prog.outputs))

    # Extract CP-SAT's own direct tier assignment on reordered SSA as a guaranteed upper bound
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

    assign, exact_sc, _ = solve_tier_exact(
        reordered, max_tier=max(7, max_tier), need_assignment=True, time_limit=0.6
    )
    if cp_assign is not None and (assign is None or cp_sc <= exact_sc):
        return reordered, cp_assign, cp_sc
    return reordered, assign, exact_sc
