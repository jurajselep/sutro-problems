#!/usr/bin/env python3
"""Wave 3 Attempt 0011 (`ub_hybrid_cpsat`):
  Part 1: Local Algebraic Rank-Reduction Hybrids (`63`-mul 1-block, `62`-mul Shared-A/Shared-B
          2-block, `60`-mul 4-block, local degree-<=2 Winograd-1968, and `49`-mul 2-level Strassen)
          scored under exact `2t-1` per-tier HiGHS LP/MILP + Unison CP-SAT polish.
  Part 2: Deep 8-Worker OR-Tools CP-SAT (`AddCumulative` + dynamic `last_read` + universal 15-way
          associative `(2+2)`/chain reduction-tree gadget) with warm-start calibration (`667` in
          `< 0.5s`) and strict `total_cost <= 666` cutoff across:
            (a) Wide-band (`band = 32`) + 15^16 tree choices on diverse `667` elites (`best_667`,
                `transpose(best_667)`, `pool_cand_01_667` & `max_addr=36` spill-free schedule,
                and variable-copy `K=19..22` elites).
            (b) Unrestricted 65-op half-program LNS windows (`[0:65]`, `[33:98]`, `[67:132]`),
                recording exact formal `INFEASIBLE` optimality certificates for `<= 666`.

Strict CPU policy: `OMP_NUM_THREADS=1`, sequential 8-worker CP-SAT (`max 8 threads total`).
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import argparse
import glob
import json
import sys
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

WORK_DIR = Path(__file__).resolve().parent
ATTEMPT_DIR = WORK_DIR.parent
SWARM_DIR = ATTEMPT_DIR.parent.parent
REPO_ROOT = SWARM_DIR.parent
CANDIDATE_IR_PATH = ATTEMPT_DIR / "candidate" / "best_4x4.ir"
RESULTS_JSON_PATH = WORK_DIR / "results_summary.json"

A0007_WORK = ATTEMPT_DIR.parent / "attempt_0007_ub_phys_sa_cpp_bitmask_phys_sa" / "work"
A0009_WORK = ATTEMPT_DIR.parent / "attempt_0009_ub_relay_sa_multi_hop_copy_split_panel_milp" / "work"

for p in (str(WORK_DIR), str(A0009_WORK), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import matmul  # noqa: E402
from matmul import matmul as mm  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

from exact_alloc import (  # noqa: E402
    TIER_CAPS_8,
    SSAOp,
    SSAProgram,
    canonicalize_ssa,
    color_tiers_fast,
    decompile_semantics,
    emit_ir_from_ssa,
    extract_liveness_and_cliques,
    parse_ir_to_ssa,
    solve_tier_exact,
    transpose_ssa,
    verify_and_score_ir,
    verify_classical_ssa,
)
from algebraic_hybrids import evaluate_all_hybrid_families  # noqa: E402


@dataclass
class CPSATResult:
    status_name: str
    score: Optional[int]
    best_bound: Optional[float]
    wall_time: float
    num_branches: int
    num_conflicts: int
    ir_text: Optional[str] = None
    max_addr: Optional[int] = None


def extract_hint_tiers_from_ir_or_milp(
    prog: SSAProgram, max_tier: int = 7
) -> Optional[list[int]]:
    """Compute exact 2t-1 initial tier assignment (1..max_tier) for warm-starting CP-SAT."""
    nV, birth, end, reads, _, _ = extract_liveness_and_cliques(prog)
    asg, sc, _ = solve_tier_exact(
        prog, max_tier=max_tier, need_assignment=True, time_limit=1.0
    )
    if asg is None:
        return None
    tiers = []
    for v in range(nV):
        if end[v] <= birth[v]:
            tiers.append(1)
        else:
            a = asg[v]
            t = int((a - 1) ** 0.5) + 1
            while (t - 1) ** 2 + 1 > a:
                t -= 1
            while t ** 2 < a:
                t += 1
            tiers.append(t)
    return tiers


def solve_unison_cpsat(
    prog: SSAProgram,
    *,
    band: Optional[int] = 32,
    window: Optional[tuple[int, int]] = None,
    enable_trees: bool = True,
    max_tier: int = 7,
    strict_ub: Optional[int] = None,
    minimize: bool = True,
    init_tiers: Optional[list[int]] = None,
    use_hints: bool = True,
    fast_presolve: bool = False,
    num_workers: int = 8,
    time_limit: float = 10.0,
) -> CPSATResult:
    """Exact Unison OR-Tools CP-SAT model (`AddCumulative` with capacities `2t - 1`):
      - Dynamic live intervals `[birth[v], last_read[v])` via `AddMaxEquality`
      - Optional universal 15-way (`12 chain + 3 (2+2) balanced`) associative reduction-tree
        selection per output `c`
      - Either wide-band (`+-band` across all M ops) OR unrestricted half-program LNS window
        `[w_lo, w_hi)` (with ops outside `[w_lo, w_hi)` fixed at `i + 1` and ALL `nV` global
        tier variables free).
    """
    prog = canonicalize_ssa(prog)
    M = len(prog.ops)
    nV = 32 + M

    # Identify flexible classical outputs if enable_trees=True
    flex_outputs: dict[int, tuple[list[int], list[int]]] = {}
    flex_c_of_val: dict[int, int] = {}
    raw_reads = [0] * nV
    for op in prog.ops:
        for s in op.srcs:
            raw_reads[s] += 1
    for o in prog.outputs:
        raw_reads[o] += 1

    if enable_trees and verify_classical_ssa(prog):
        sem = decompile_semantics(prog)
        muls_by_c: dict[int, list[int]] = defaultdict(list)
        adds_by_c: dict[int, list[int]] = defaultdict(list)
        for idx, op in enumerate(prog.ops):
            tag = sem[op.dest]
            if tag[0] == "C":
                if op.code == "mul":
                    muls_by_c[tag[1]].append(idx)
                elif op.code == "add":
                    adds_by_c[tag[1]].append(idx)
        for c in range(16):
            ms = muls_by_c[c]
            ads = sorted(adds_by_c[c])
            if len(ms) != 4 or len(ads) != 3 or (32 + ads[2]) != prog.outputs[c]:
                continue
            if any(raw_reads[32 + m] != 1 for m in ms) or any(raw_reads[32 + a] != 1 for a in ads):
                continue
            if window is not None:
                w_lo, w_hi = window
                # Only rewire outputs whose 3 adds lie inside the unrestricted LNS window
                if not all(w_lo <= a < w_hi for a in ads):
                    continue
            flex_outputs[c] = (ms, ads)
            for m in ms:
                flex_c_of_val[32 + m] = c
            for a in ads:
                flex_c_of_val[32 + a] = c

    # Fixed readers for non-flexible values
    readers_of: list[list[int]] = [[] for _ in range(nV)]
    for idx, op in enumerate(prog.ops):
        # If idx is a flexible add, its operands are controlled by tree booleans (all C values in flex_outputs)
        is_flex_add = (32 + idx) in flex_c_of_val and prog.ops[idx].code == "add"
        if is_flex_add:
            continue
        for s in op.srcs:
            readers_of[s].append(idx)

    out_set = set(prog.outputs)
    model = cp_model.CpModel()

    # Compute transitive fixed-DAG ancestors/descendants for tightest valid step domains!
    fixed_preds: list[set[int]] = [set() for _ in range(M)]
    for cons_idx, op in enumerate(prog.ops):
        is_flex_add = (32 + cons_idx) in flex_c_of_val and op.code == "add"
        if is_flex_add:
            # Even for flex_outputs, every add_m of output c must come after at least (m+2 if m<2 else 4) muls/adds!
            continue
        for s in op.srcs:
            if s >= 32:
                fixed_preds[cons_idx].add(s - 32)
    for c, (ms, ads) in flex_outputs.items():
        # a0 < a1 < a2 is invariant across all 15 trees, and a2 is after all 4 muls!
        fixed_preds[ads[1]].add(ads[0])
        fixed_preds[ads[2]].add(ads[1])
        for m_idx in ms:
            fixed_preds[ads[2]].add(m_idx)

    anc: list[set[int]] = [set() for _ in range(M)]
    for i in range(M):
        s_anc = set(fixed_preds[i])
        for p_idx in fixed_preds[i]:
            s_anc |= anc[p_idx]
        anc[i] = s_anc

    desc: list[set[int]] = [set() for _ in range(M)]
    for i in range(M - 1, -1, -1):
        for p_idx in anc[i]:
            desc[p_idx].add(i)

    # Step position variables pos[0..M-1] in 1..M
    pos: list[cp_model.IntVar | int] = []
    if window is not None:
        w_lo, w_hi = window
        assert 0 <= w_lo < w_hi <= M
        win_vars = []
        for i in range(M):
            if w_lo <= i < w_hi:
                n_anc_w = sum(1 for a in anc[i] if w_lo <= a < w_hi)
                n_desc_w = sum(1 for d in desc[i] if w_lo <= d < w_hi)
                lo = w_lo + 1 + n_anc_w
                hi = w_hi - n_desc_w
                pv = model.NewIntVar(lo, hi, f"pos_{i}")
                pos.append(pv)
                win_vars.append(pv)
            else:
                pos.append(i + 1)
        model.AddAllDifferent(win_vars)
    else:
        assert band is not None
        for i in range(M):
            lo = max(1 + len(anc[i]), i + 1 - band)
            hi = min(M - len(desc[i]), i + 1 + band)
            pos.append(model.NewIntVar(lo, hi, f"pos_{i}"))
        model.AddAllDifferent(pos)  # type: ignore[arg-type]

    # Standard RAW precedence for fixed edges
    for cons_idx, op in enumerate(prog.ops):
        is_flex_add = (32 + cons_idx) in flex_c_of_val and op.code == "add"
        if is_flex_add:
            continue
        for s in op.srcs:
            if s >= 32:
                prod_idx = s - 32
                if isinstance(pos[prod_idx], int) and isinstance(pos[cons_idx], int):
                    assert pos[prod_idx] + 1 <= pos[cons_idx]
                else:
                    model.Add(pos[prod_idx] + 1 <= pos[cons_idx])

    # Flexible 15-way reduction-tree variables & end_vars
    end_vars: dict[int, cp_model.IntVar | int] = {}
    tree_vars: dict[int, tuple[cp_model.IntVar, list[list[cp_model.IntVar]]]] = {}

    for c, (ms, ads) in flex_outputs.items():
        a0, a1, a2 = ads
        model.Add(pos[a0] + 1 <= pos[a1])
        model.Add(pos[a1] + 1 <= pos[a2])
        is_bal = model.NewBoolVar(f"bal_{c}")
        u = [[model.NewBoolVar(f"ul_{c}_{k}_{m}") for m in range(3)] for k in range(4)]
        tree_vars[c] = (is_bal, u)

        for k in range(4):
            model.AddExactlyOne(u[k])
            pk_v = 32 + ms[k]
            ev = model.NewIntVar(1, M, f"end_{pk_v}")
            for m in range(3):
                model.Add(ev == pos[ads[m]]).OnlyEnforceIf(u[k][m])
                model.Add(pos[ms[k]] + 1 <= pos[ads[m]]).OnlyEnforceIf(u[k][m])
            end_vars[pk_v] = ev

        model.Add(sum(u[k][0] for k in range(4)) == 2)
        model.Add(sum(u[k][1] for k in range(4)) == 1 + is_bal)
        model.Add(sum(u[k][2] for k in range(4)) == 1 - is_bal)

        ev_a0 = model.NewIntVar(1, M, f"end_{32 + a0}")
        model.Add(ev_a0 == pos[a1]).OnlyEnforceIf(is_bal.Not())
        model.Add(ev_a0 == pos[a2]).OnlyEnforceIf(is_bal)
        end_vars[32 + a0] = ev_a0
        end_vars[32 + a1] = pos[a2]
        end_vars[32 + a2] = M + 1

    # Remaining end_vars (inputs, copies, and non-flexible C values)
    for v in range(nV):
        if v in end_vars:
            continue
        if v in out_set:
            end_vars[v] = M + 1
        else:
            r_ops = readers_of[v]
            if len(r_ops) == 0:
                end_vars[v] = 1
            elif len(r_ops) == 1:
                end_vars[v] = pos[r_ops[0]]
            else:
                r_positions = [pos[j] for j in r_ops]
                if all(isinstance(rp, int) for rp in r_positions):
                    end_vars[v] = max(r_positions)  # type: ignore[arg-type]
                else:
                    ev = model.NewIntVar(1, M, f"end_{v}")
                    model.AddMaxEquality(ev, r_positions)
                    end_vars[v] = ev

    # Live intervals [birth[v], end[v]) and exact per-tier capacities 2t - 1
    caps = TIER_CAPS_8[:max_tier]
    x = [[model.NewBoolVar(f"x_{v}_{ti}") for ti in range(max_tier)] for v in range(nV)]
    for v in range(nV):
        model.AddExactlyOne(x[v])

    # Unconditional core-clique linear cuts across gaps g = 1..M+1 (pure Python bounds)
    pos_lo = []
    pos_hi = []
    if window is not None:
        w_lo, w_hi = window
        for i in range(M):
            if w_lo <= i < w_hi:
                pos_lo.append(w_lo + 1 + sum(1 for a in anc[i] if w_lo <= a < w_hi))
                pos_hi.append(w_hi - sum(1 for d in desc[i] if w_lo <= d < w_hi))
            else:
                pos_lo.append(i + 1)
                pos_hi.append(i + 1)
    else:
        assert band is not None
        for i in range(M):
            pos_lo.append(max(1 + len(anc[i]), i + 1 - band))
            pos_hi.append(min(M - len(desc[i]), i + 1 + band))

    max_birth_v = [0 if v < 32 else pos_hi[v - 32] for v in range(nV)]
    min_end_v = []
    for v in range(nV):
        if v in out_set:
            min_end_v.append(M + 1)
        elif v in flex_c_of_val:
            c = flex_c_of_val[v]
            _, ads = flex_outputs[c]
            # Earliest consumer among ads[0..2]
            min_end_v.append(pos_lo[ads[0]] if v - 32 != ads[0] else pos_lo[ads[1]])
        elif not readers_of[v]:
            min_end_v.append(1)
        else:
            min_end_v.append(max(pos_lo[r] for r in readers_of[v]))

    raw_core_clqs: set[tuple[int, ...]] = set()
    for g in range(1, M + 2):
        clq = tuple(v for v in range(nV) if max_birth_v[v] < g <= min_end_v[v])
        if len(clq) > 1:
            raw_core_clqs.add(clq)
    for clq in raw_core_clqs:
        for ti in range(max_tier):
            if len(clq) > caps[ti]:
                model.Add(sum(x[v][ti] for v in clq) <= caps[ti])

    tier_ivs: list[list[cp_model.IntervalVar]] = [[] for _ in range(max_tier)]
    span_vars: dict[int, cp_model.IntVar | int] = {}
    for v in range(nV):
        bv = 0 if v < 32 else pos[v - 32]
        ev = end_vars[v]
        if isinstance(bv, int) and isinstance(ev, int):
            sv: cp_model.IntVar | int = ev - bv
            assert sv >= 1
        else:
            sv = model.NewIntVar(1, M + 1, f"span_{v}")
            model.Add(sv == ev - bv)
        span_vars[v] = sv
        for ti in range(max_tier):
            iv = model.NewOptionalIntervalVar(bv, sv, ev, x[v][ti], f"iv_{v}_{ti}")
            tier_ivs[ti].append(iv)

    for ti in range(max_tier):
        model.AddCumulative(tier_ivs[ti], [1] * nV, caps[ti])

    total_cost = sum(
        raw_reads[v] * (ti + 1) * x[v][ti]
        for v in range(nV)
        for ti in range(max_tier)
    )
    if strict_ub is not None:
        model.Add(total_cost <= strict_ub)
    if minimize:
        model.Minimize(total_cost)

    # Complete 100% deduplicated variable warm-start hints (pos, tree vars, end_vars, span_vars, x)
    if use_hints:
        hinted_idx: set[int] = set()

        def hint_once(var: cp_model.IntVar | int, val: int) -> None:
            if isinstance(var, int):
                return
            vidx = var.Index()
            if vidx not in hinted_idx:
                hinted_idx.add(vidx)
                model.AddHint(var, int(val))

        _, orig_birth, orig_end, _, _, _ = extract_liveness_and_cliques(prog)
        for i in range(M):
            hint_once(pos[i], i + 1)
        for c, (ms, ads) in flex_outputs.items():
            is_bal, u = tree_vars[c]
            a0, a1, a2 = ads
            s_a2 = set(prog.ops[a2].srcs)
            h_bal = 1 if ((32 + a0) in s_a2 and (32 + a1) in s_a2) else 0
            hint_once(is_bal, h_bal)
            for k in range(4):
                pk_v = 32 + ms[k]
                for m in range(3):
                    hint_once(u[k][m], 1 if pk_v in prog.ops[ads[m]].srcs else 0)
        for v in range(nV):
            hint_once(end_vars[v], orig_end[v])
            hint_once(span_vars[v], orig_end[v] - orig_birth[v])
        if init_tiers is not None and len(init_tiers) == nV and all(1 <= t <= max_tier for t in init_tiers):
            for v in range(nV):
                for ti in range(max_tier):
                    hint_once(x[v][ti], 1 if init_tiers[v] == ti + 1 else 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = int(num_workers)
    if fast_presolve:
        solver.parameters.cp_model_probing_level = 0
        solver.parameters.max_presolve_iterations = 1
    if strict_ub is not None and use_hints:
        if strict_ub < 667:
            solver.parameters.repair_hint = True
        else:
            solver.parameters.debug_crash_on_bad_hint = True

    t0 = time.perf_counter()
    status = solver.Solve(model)
    dt = time.perf_counter() - t0
    st_name = solver.StatusName(status)

    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return CPSATResult(
            status_name=st_name,
            score=None,
            best_bound=solver.BestObjectiveBound() if minimize else None,
            wall_time=dt,
            num_branches=solver.NumBranches(),
            num_conflicts=solver.NumConflicts(),
        )

    # Reconstruct SSAProgram (including any rewritten associative reduction trees!)
    rebuilt_ops = list(prog.ops)
    for c, (ms, ads) in flex_outputs.items():
        is_bal, u = tree_vars[c]
        a0, a1, a2 = ads
        l0 = [32 + ms[k] for k in range(4) if solver.Value(u[k][0]) == 1]
        assert len(l0) == 2
        rebuilt_ops[a0] = SSAOp("add", 32 + a0, (l0[0], l0[1]))
        if solver.Value(is_bal) == 0:
            l1 = [32 + ms[k] for k in range(4) if solver.Value(u[k][1]) == 1]
            l2 = [32 + ms[k] for k in range(4) if solver.Value(u[k][2]) == 1]
            assert len(l1) == 1 and len(l2) == 1
            rebuilt_ops[a1] = SSAOp("add", 32 + a1, (32 + a0, l1[0]))
            rebuilt_ops[a2] = SSAOp("add", 32 + a2, (32 + a1, l2[0]))
        else:
            l1 = [32 + ms[k] for k in range(4) if solver.Value(u[k][1]) == 1]
            assert len(l1) == 2
            rebuilt_ops[a1] = SSAOp("add", 32 + a1, (l1[0], l1[1]))
            rebuilt_ops[a2] = SSAOp("add", 32 + a2, (32 + a0, 32 + a1))

    order = sorted(
        range(M),
        key=lambda i: pos[i] if isinstance(pos[i], int) else solver.Value(pos[i]),
    )
    ordered_ops = [rebuilt_ops[i] for i in order]
    reordered = canonicalize_ssa(SSAProgram(ordered_ops, prog.outputs))
    assert len(reordered.ops) == M

    cp_tiers = [0] * nV
    for u_in in range(32):
        cp_tiers[u_in] = next(ti + 1 for ti in range(max_tier) if solver.Value(x[u_in][ti]))
    for new_idx, old_idx in enumerate(order):
        old_v = 32 + old_idx
        cp_tiers[32 + new_idx] = next(
            ti + 1 for ti in range(max_tier) if solver.Value(x[old_v][ti])
        )

    nV_r, birth_r, end_r, reads_r, _, _ = extract_liveness_and_cliques(reordered)
    assign = color_tiers_fast(nV_r, birth_r, end_r, reads_r, cp_tiers)
    ir_text = emit_ir_from_ssa(reordered, assign)
    verified_sc = verify_and_score_ir(ir_text)
    max_a = max(assign.values())

    return CPSATResult(
        status_name=st_name,
        score=verified_sc,
        best_bound=solver.BestObjectiveBound() if minimize else None,
        wall_time=dt,
        num_branches=solver.NumBranches(),
        num_conflicts=solver.NumConflicts(),
        ir_text=ir_text,
        max_addr=max_a,
    )


def build_diverse_elite_pool() -> list[tuple[str, SSAProgram, int, int]]:
    """Assemble diverse 667 (and K=19/22 near-667) elites:
      1. best_667 (K=20, max_addr=37)
      2. transpose(best_667) (K=20, B-row / A-col dual)
      3. a0007/pool_cand_01_667 + exact tier<=6 CP-SAT schedule (`max_addr=36`, zero Tier-7 spills!)
      4. K=21 667 elite from a0009/seeds (`splitSuf`)
      5. Maximally contraction-diverse K=20 667 elites from a0007 & a0009/sa_pool
      6. K=19 (668, coal) & K=22 (splitSuf + extra B-split) variable-copy elites to test K != 20 under band=32!
    Returns list of (name, prog, orig_score, n_copies).
    """
    elites: list[tuple[str, SSAProgram, int, int]] = []
    seen_sigs: set[tuple] = set()

    def sig_of(p: SSAProgram) -> tuple:
        sem = decompile_semantics(p)
        mul_seq = []
        for op in p.ops:
            if op.code == "mul":
                t = sem[op.dest]
                mul_seq.append((t[1], t[2]))
        ncopy = sum(1 for op in p.ops if op.code == "copy")
        return (ncopy, tuple(mul_seq))

    # 1. best_667
    raw_667 = (SWARM_DIR / "BEST" / "best_4x4.ir").read_text(encoding="utf-8")
    p667, _ = parse_ir_to_ssa(raw_667)
    p667 = canonicalize_ssa(p667)
    elites.append(("best_667_K20", p667, 667, 20))
    seen_sigs.add(sig_of(p667))

    # 2. transpose(best_667)
    p667_t = transpose_ssa(p667)
    elites.append(("transpose_best_667_K20", p667_t, 667, 20))
    seen_sigs.add(sig_of(p667_t))

    # 3. pool_cand_01_667 + synthesize its exact max_addr=36 (tier<=6) 667 schedule!
    p01_path = A0007_WORK / "pool_cand_01_667.ir"
    if p01_path.exists():
        p01, _ = parse_ir_to_ssa(p01_path.read_text(encoding="utf-8"))
        p01 = canonicalize_ssa(p01)
        elites.append(("a0007_pool_cand_01_K20", p01, 667, 20))
        seen_sigs.add(sig_of(p01))
        res_t6 = solve_unison_cpsat(
            p01,
            band=16,
            enable_trees=False,
            max_tier=6,
            strict_ub=667,
            minimize=True,
            init_tiers=None,
            use_hints=True,
            num_workers=8,
            time_limit=2.5,
        )
        if res_t6.score is not None and res_t6.ir_text is not None:
            p01_t6, _ = parse_ir_to_ssa(res_t6.ir_text)
            p01_t6 = canonicalize_ssa(p01_t6)
            elites.append((f"pool_cand_01_tier6_maxaddr{res_t6.max_addr}_K20", p01_t6, res_t6.score, 20))
            seen_sigs.add(sig_of(p01_t6))

    # 4. Scan a0009/seeds & sa_pool & a0007 for K=21 (667), K=19 (668), and diverse K=20 (667)
    seed_files = (
        sorted(glob.glob(str(A0009_WORK / "seeds" / "*.ir")))
        + sorted(glob.glob(str(A0009_WORK / "sa_pool" / "*.ir")))
        + sorted(glob.glob(str(A0007_WORK / "pool_cand_*_667.ir")))
    )
    added_k19 = 0
    added_k21 = 0
    added_div20 = 0
    k21_ref: Optional[SSAProgram] = None

    for sf in seed_files:
        txt = Path(sf).read_text(encoding="utf-8")
        sc = matmul.score_4x4(txt)
        if sc > 668:
            continue
        p, _ = parse_ir_to_ssa(txt)
        p = canonicalize_ssa(p)
        ncopy = sum(1 for op in p.ops if op.code == "copy")
        sg = sig_of(p)
        bname = Path(sf).stem
        if ncopy == 21 and sc == 667 and added_k21 < 1:
            elites.append((f"a0009_{bname}_K21", p, sc, 21))
            seen_sigs.add(sg)
            added_k21 += 1
            k21_ref = p
        elif ncopy == 19 and sc <= 668 and added_k19 < 1:
            elites.append((f"a0009_{bname}_K19", p, sc, 19))
            seen_sigs.add(sg)
            added_k19 += 1
        elif ncopy == 20 and sc == 667 and sg not in seen_sigs and added_div20 < 2:
            elites.append((f"div_{bname}_K20", p, sc, 20))
            seen_sigs.add(sg)
            added_div20 += 1

    # 5. Construct a K=22 split elite (splitting a late B[0,*] read on k21_ref or p667)
    base_for_22 = k21_ref if k21_ref is not None else p667
    sem22 = decompile_semantics(base_for_22)
    # Split B[0,1] before Row 2's first use so K increases by +1 (to K=22 if k21_ref)
    for target_b in ((0, 1), (0, 2)):
        # Find SSA id of target_b read in late half
        late_readers = [
            idx for idx, op in enumerate(base_for_22.ops)
            if idx >= 70 and any(sem22[s] == ("B", target_b[0], target_b[1]) for s in op.srcs)
        ]
        if len(late_readers) >= 2:
            first_idx = late_readers[0]
            b_val = next(s for s in base_for_22.ops[first_idx].srcs if sem22[s] == ("B", target_b[0], target_b[1]))
            nid = max(op.dest for op in base_for_22.ops) + 1
            new_ops = []
            for idx, op in enumerate(base_for_22.ops):
                if idx == first_idx:
                    new_ops.append(SSAOp("copy", nid, (b_val,)))
                if idx in late_readers:
                    new_ops.append(SSAOp(op.code, op.dest, tuple(nid if s == b_val else s for s in op.srcs)))
                else:
                    new_ops.append(op)
            p22 = canonicalize_ssa(SSAProgram(new_ops, base_for_22.outputs))
            nc22 = sum(1 for op in p22.ops if op.code == "copy")
            _, sc22, _ = solve_tier_exact(p22, max_tier=7, need_assignment=False, time_limit=0.5)
            if nc22 == 22:
                elites.append((f"split_B{target_b[0]}{target_b[1]}_K22", p22, sc22, 22))
                break

    return elites


def maybe_promote_candidate(ir_text: str, label: str) -> int:
    sc = verify_and_score_ir(ir_text)
    if sc < 667:
        CANDIDATE_IR_PATH.write_text(ir_text, encoding="utf-8")
        print(f"*** [BREAKTHROUGH < 667!] {label}: verified score = {sc} -> saved to {CANDIDATE_IR_PATH} ***", flush=True)
    return sc


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--stage", choices=["all", "hybrids", "calibrate", "deep_cpsat"], default="all")
    args = parser.parse_args()

    t_global = time.perf_counter()
    summary_data: dict = {"hybrids": {}, "warmstart": {}, "half_program_certs": [], "wide_band": []}

    # ------------------------------------------------------------------
    # Warm-start calibration (< 0.5s exact 667 check on best_667.ir!)
    # ------------------------------------------------------------------
    if args.stage in ("all", "calibrate", "deep_cpsat"):
        raw_667 = (SWARM_DIR / "BEST" / "best_4x4.ir").read_text(encoding="utf-8")
        p667, _ = parse_ir_to_ssa(raw_667)
        p667 = canonicalize_ssa(p667)
        t_hint0 = time.perf_counter()
        hints_667 = extract_hint_tiers_from_ir_or_milp(p667, max_tier=7)
        ws_res = solve_unison_cpsat(
            p667,
            band=32,
            enable_trees=True,
            max_tier=7,
            strict_ub=None,
            minimize=True,
            init_tiers=hints_667,
            use_hints=True,
            fast_presolve=True,
            num_workers=1,
            time_limit=0.25,
        )
        ws_total = time.perf_counter() - t_hint0
        print(
            f"[Calibrate Warm-Start] status={ws_res.status_name} | verified_score={ws_res.score} "
            f"| cpsat_wall={ws_res.wall_time:.3f}s (total={ws_total:.3f}s) | max_addr={ws_res.max_addr}",
            flush=True,
        )
        assert ws_res.score == 667 and ws_res.wall_time < 0.5, (
            f"Warm-start failed calibration: score={ws_res.score}, time={ws_res.wall_time:.3f}s"
        )
        summary_data["warmstart"] = {
            "score": ws_res.score,
            "cpsat_wall_s": round(ws_res.wall_time, 4),
            "total_wall_s": round(ws_total, 4),
            "status": ws_res.status_name,
        }

    # ------------------------------------------------------------------
    # Part 1: Local Algebraic Rank-Reduction Hybrids
    # ------------------------------------------------------------------
    if args.stage in ("all", "hybrids"):
        print("\n=== PART 1: Local Algebraic Rank-Reduction Hybrids ===", flush=True)
        hyb = evaluate_all_hybrid_families()
        for fk, (bsc, bnm, _bprog, bir) in hyb.items():
            maybe_promote_candidate(bir, fk)
            summary_data["hybrids"][fk] = {"best_score": bsc, "best_variant": bnm}

    if args.stage in ("hybrids", "calibrate"):
        print(f"\n[Stage {args.stage} finished in {time.perf_counter() - t_global:.2f}s]", flush=True)
        return

    # ------------------------------------------------------------------
    # Part 2A: Unrestricted 65-Op Half-Program LNS Windows (obj <= 666 & tier<=6 check)
    # ------------------------------------------------------------------
    print("\n=== PART 2A: Unrestricted 65-Op Half-Program LNS Windows ===", flush=True)
    elites = build_diverse_elite_pool()
    print(f"Loaded {len(elites)} diverse elites: {[ (nm, sc, k) for nm, _, sc, k in elites ]}", flush=True)

    p667 = elites[0][1]
    M667 = len(p667.ops)  # 132
    windows_65 = [
        ("prefix_[0:65]", (0, 65)),
        ("middle_[33:98]", (33, 98)),
        ("suffix_[67:132]", (67, M667)),
    ]

    for max_t, ub_cut, tag_goal in ((6, 667, "tier<=6_ub667"), (7, 666, "tier<=7_ub666")):
        for w_label, (w_lo, w_hi) in windows_65:
            for tree_flag in ((False, True) if max_t == 7 else (True,)):
                mode_tag = f"{tag_goal}_{'free65+15trees' if tree_flag else 'free65_fixedDAG'}"
                res = solve_unison_cpsat(
                    p667,
                    band=None,
                    window=(w_lo, w_hi),
                    enable_trees=tree_flag,
                    max_tier=max_t,
                    strict_ub=ub_cut,
                    minimize=False,
                    init_tiers=None,
                    use_hints=False,
                    fast_presolve=False,
                    num_workers=8,
                    time_limit=3.5 if max_t == 6 else 4.5,
                )
                print(
                    f"[HalfProg best_667 {w_label:15s} {mode_tag:30s}] "
                    f"status={res.status_name:10s} | score={res.score} | max_a={res.max_addr} "
                    f"| time={res.wall_time:.2f}s | branches={res.num_branches} | conflicts={res.num_conflicts}",
                    flush=True,
                )
                if res.score is not None and res.ir_text is not None:
                    maybe_promote_candidate(res.ir_text, f"HalfProg_{w_label}_{mode_tag}")
                summary_data["half_program_certs"].append({
                    "elite": "best_667_K20",
                    "window": f"[{w_lo}:{w_hi}]",
                    "mode": mode_tag,
                    "status": res.status_name,
                    "score": res.score,
                    "max_addr": res.max_addr,
                    "wall_s": round(res.wall_time, 3),
                    "branches": res.num_branches,
                    "conflicts": res.num_conflicts,
                })

    p01_el = next((el for el in elites if "pool_cand_01" in el[0]), None)
    if p01_el is not None:
        res_p01_t6 = solve_unison_cpsat(
            p01_el[1],
            band=32,
            window=None,
            enable_trees=True,
            max_tier=6,
            strict_ub=667,
            minimize=False,
            init_tiers=None,
            use_hints=False,
            fast_presolve=True,
            num_workers=8,
            time_limit=4.0,
        )
        print(
            f"[SpillFreeCheck {p01_el[0]} band=32+15trees tier<=6 ub<=667] "
            f"status={res_p01_t6.status_name} | score={res_p01_t6.score} | max_addr={res_p01_t6.max_addr} "
            f"| time={res_p01_t6.wall_time:.2f}s | branches={res_p01_t6.num_branches} | conflicts={res_p01_t6.num_conflicts}",
            flush=True,
        )
        summary_data["p01_tier6_ub667_check"] = {
            "status": res_p01_t6.status_name,
            "score": res_p01_t6.score,
            "max_addr": res_p01_t6.max_addr,
            "wall_s": round(res_p01_t6.wall_time, 3),
            "branches": res_p01_t6.num_branches,
            "conflicts": res_p01_t6.num_conflicts,
        }

    # ------------------------------------------------------------------
    # Part 2B: Wide-Band (band = 32) + Universal 15^16 Reduction Trees (obj <= 666)
    # ------------------------------------------------------------------
    print("\n=== PART 2B: Wide-Band (band=32) + 15^16 Associative Trees Across Diverse Elites (obj <= 666) ===", flush=True)
    for idx, (el_name, el_prog, el_sc, el_k) in enumerate(elites):
        elapsed = time.perf_counter() - t_global
        rem_budget = 88.0 - elapsed
        if rem_budget <= 2.5:
            break
        per_elite_time = min(5.5, max(3.0, rem_budget / max(1, len(elites) - idx)))
        res = solve_unison_cpsat(
            el_prog,
            band=32,
            window=None,
            enable_trees=True,
            max_tier=7,
            strict_ub=666,
            minimize=False,
            init_tiers=None,
            use_hints=False,
            fast_presolve=True,
            num_workers=8,
            time_limit=per_elite_time,
        )
        print(
            f"[WideBand32+Trees {el_name:36s} (orig={el_sc}, K={el_k})] "
            f"status={res.status_name:9s} | score={res.score} | time={res.wall_time:.2f}s "
            f"| branches={res.num_branches} | conflicts={res.num_conflicts}",
            flush=True,
        )
        if res.score is not None and res.ir_text is not None:
            maybe_promote_candidate(res.ir_text, f"WideBand32_{el_name}")
        summary_data["wide_band"].append({
            "elite": el_name,
            "orig_score": el_sc,
            "K": el_k,
            "status": res.status_name,
            "score": res.score,
            "wall_s": round(res.wall_time, 3),
            "branches": res.num_branches,
            "conflicts": res.num_conflicts,
        })

    total_wall = time.perf_counter() - t_global
    cand_sc = verify_and_score_ir(CANDIDATE_IR_PATH.read_text(encoding="utf-8"))
    summary_data["total_wall_s"] = round(total_wall, 2)
    summary_data["final_candidate_score"] = cand_sc
    RESULTS_JSON_PATH.write_text(json.dumps(summary_data, indent=2), encoding="utf-8")
    print(
        f"\n=== ALL DONE in {total_wall:.2f}s | Certified candidate/best_4x4.ir score = {cand_sc} ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
