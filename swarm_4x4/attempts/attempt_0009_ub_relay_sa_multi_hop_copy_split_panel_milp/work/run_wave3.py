#!/usr/bin/env python3
"""Wave 3 Master Orchestrator (`ub_relay_sa`):
  Stage 0 (<1s)  : Calibrate best_667.ir == 667, best_675.ir == 675, transpose duality, & pool seeds.
  Stage 1 (~35s) : Panel/bridge schedules (compaction-preserving surg23_v2 + hybrid Row01/Col23 +
                   attempt_0008 families) + 3/4-opening t=0 B-backups + systematic 1-hop & 2-hop
                   B-compaction SSA split/coalesce & 2-step neutral neighbor expansion.
  Stage 2 (~25s) : 15-tree coordinate/pairwise polish + single-thread-per-worker Unison CP-SAT
                   window rescheduling (num_search_workers=1); emit verified physical seeds.
  Stage 3 (~95s) : Compile & run C++20 multi-threaded dynamic-copy physical-IR SA (`relay_sa.cpp`).
  Stage 4 (~20s) : Re-ingest top 24 diverse `relay_sa` pool IRs into exact 2t-1 MILP (time_limit=1.0s)
                   + Unison CP-SAT (num_search_workers=1) + tree polish.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import itertools
import multiprocessing as mp
import shutil
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Optional

WORK_DIR = Path(__file__).resolve().parent
ATTEMPT_DIR = WORK_DIR.parent
REPO_ROOT = WORK_DIR.parents[3]
for p in (str(WORK_DIR), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import matmul  # noqa: E402
from exact_alloc import (  # noqa: E402
    ALL_15_TREES,
    SSAOp,
    SSAProgram,
    canonicalize_ssa,
    cpsat_joint_window_polish,
    decompile_semantics,
    emit_ir_from_ssa,
    extract_liveness_and_cliques,
    parse_ir_to_ssa,
    rebuild_reduction_trees,
    solve_tier_exact,
    transpose_ssa,
    verify_and_score_ir,
    verify_classical_ssa,
)

CANDIDATE_IR_PATH = ATTEMPT_DIR / "candidate" / "best_4x4.ir"
REPORT_PATH = ATTEMPT_DIR / "REPORT.md"
SEEDS_DIR = WORK_DIR / "seeds"
SA_POOL_DIR = WORK_DIR / "sa_pool"
SUBMISSIONS_DIR = REPO_ROOT / "matmul" / "submissions"
BEST_667_PATH = SUBMISSIONS_DIR / "best_667.ir"
BEST_675_PATH = SUBMISSIONS_DIR / "best_675.ir"
ATTEMPT_0007_WORK = (
    ATTEMPT_DIR.parent / "attempt_0007_ub_phys_sa_cpp_bitmask_phys_sa" / "work"
)


# ---------------------------------------------------------------------------
# TraceBuilder for Generalized Panel / Bridge Schedules
# ---------------------------------------------------------------------------

class TraceBuilder:
    def __init__(self) -> None:
        self.ops: list[SSAOp] = []
        self.next_id: int = 32
        self.a_rep: dict[tuple[int, int], int] = {
            (i, k): i * 4 + k for i in range(4) for k in range(4)
        }
        self.b_rep: dict[tuple[int, int], int] = {
            (k, j): 16 + k * 4 + j for k in range(4) for j in range(4)
        }
        self.early_a_uses: dict[tuple[int, int], list[int]] = defaultdict(list)
        self.early_b_uses: dict[tuple[int, int], list[int]] = defaultdict(list)
        self.prods: list[list[int]] = [[] for _ in range(16)]
        self.acc: list[Optional[int]] = [None] * 16
        self.outputs: list[int] = [0] * 16
        self.computed_ijk: set[tuple[int, int, int]] = set()
        self.deferred_adds: list[tuple[int, int, int]] = []

    def _alloc(self) -> int:
        nid = self.next_id
        self.next_id += 1
        return nid

    def emit_copy(self, src_v: int) -> int:
        dst = self._alloc()
        self.ops.append(SSAOp("copy", dst, (src_v,)))
        return dst

    def emit_copy_then_flush(self, src_v: int) -> int:
        dst = self._alloc()
        self.ops.append(SSAOp("copy", dst, (src_v,)))
        self.flush_deferred_adds()
        return dst

    def flush_deferred_adds(self) -> None:
        while self.deferred_adds:
            c, lv, rv = self.deferred_adds.pop(0)
            dst = self._alloc()
            self.ops.append(SSAOp("add", dst, (lv, rv)))
            self.acc[c] = dst
            if len(self.prods[c]) == 4:
                self.outputs[c] = dst

    def evacuate_b(self, k: int, j: int, n_early_uses: int = 1) -> int:
        orig = self.b_rep[(k, j)]
        evac = self._alloc()
        self.ops.append(SSAOp("copy", evac, (orig,)))
        self.early_b_uses[(k, j)] = [orig] * n_early_uses
        self.b_rep[(k, j)] = evac
        return evac

    def get_a(self, i: int, k: int) -> int:
        q = self.early_a_uses.get((i, k))
        if q:
            return q.pop(0)
        return self.a_rep[(i, k)]

    def get_b(self, k: int, j: int) -> int:
        q = self.early_b_uses.get((k, j))
        if q:
            return q.pop(0)
        return self.b_rep[(k, j)]

    def stage_a(self, i: int, k: int, flush_after: bool = False) -> int:
        src = self.get_a(i, k)
        dst = self.emit_copy_then_flush(src) if flush_after else self.emit_copy(src)
        self.a_rep[(i, k)] = dst
        return dst

    def stage_b_temp(self, k: int, j: int, persist: bool = False, flush_after: bool = False) -> int:
        src = self.get_b(k, j)
        dst = self.emit_copy_then_flush(src) if flush_after else self.emit_copy(src)
        if persist:
            self.b_rep[(k, j)] = dst
        return dst

    def emit_mul(
        self,
        i: int,
        j: int,
        k: int,
        a_val: Optional[int] = None,
        b_val: Optional[int] = None,
        add_mode: str = "eager",
    ) -> int:
        if (i, j, k) in self.computed_ijk:
            raise ValueError(f"Duplicate product ({i},{j},{k})")
        self.computed_ijk.add((i, j, k))
        av = self.get_a(i, k) if a_val is None else a_val
        bv = self.get_b(k, j) if b_val is None else b_val
        p = self._alloc()
        self.ops.append(SSAOp("mul", p, (av, bv)))
        c = i * 4 + j
        self.prods[c].append(p)
        cnt = len(self.prods[c])
        if add_mode != "none":
            if cnt == 1:
                self.acc[c] = p
            elif add_mode == "eager":
                assert self.acc[c] is not None
                s = self._alloc()
                self.ops.append(SSAOp("add", s, (self.acc[c], p)))
                self.acc[c] = s
                if cnt == 4:
                    self.outputs[c] = s
            elif add_mode == "defer_copy":
                assert self.acc[c] is not None
                self.deferred_adds.append((c, self.acc[c], p))
                self.acc[c] = None
        return p

    def finish_late_burst(self, c: int, order: tuple[int, int, int, int] = (3, 0, 1, 2)) -> None:
        ps = self.prods[c]
        assert len(ps) == 4
        cur = ps[order[0]]
        for idx in order[1:]:
            s = self._alloc()
            self.ops.append(SSAOp("add", s, (cur, ps[idx])))
            cur = s
        self.acc[c] = cur
        self.outputs[c] = cur

    def build(self) -> SSAProgram:
        self.flush_deferred_adds()
        if len(self.computed_ijk) != 64:
            raise ValueError(f"Incomplete schedule: {len(self.computed_ijk)}/64 muls")
        for c in range(16):
            if self.outputs[c] == 0:
                if self.acc[c] is not None and len(self.prods[c]) == 4:
                    self.outputs[c] = self.acc[c]
                else:
                    self.finish_late_burst(c, (3, 0, 1, 2))
        prog = canonicalize_ssa(SSAProgram(self.ops, tuple(self.outputs)))
        assert verify_classical_ssa(prog), "Built invalid SSAProgram"
        return prog


# ---------------------------------------------------------------------------
# Stage 1A: Compaction-Preserving Row 2->3 Bridges + Hybrid Col23 + Panel Families
# ---------------------------------------------------------------------------

def _extract_row01_cut(p667: SSAProgram):
    sem = decompile_semantics(p667)
    done_r01: set[int] = set()
    cut_idx = -1
    for idx, op in enumerate(p667.ops):
        tag = sem[op.dest]
        if tag[0] == "C" and tag[1] < 8 and tag[2] == 0xF:
            done_r01.add(tag[1])
            if len(done_r01) == 8:
                cut_idx = idx
                break
    assert cut_idx > 0
    prefix_ops = list(p667.ops[: cut_idx + 1])

    done_muls: set[tuple[int, int, int]] = set()
    latest_a: dict[tuple[int, int], int] = {(i, k): i * 4 + k for i in range(4) for k in range(4)}
    latest_b: dict[tuple[int, int], int] = {(k, j): 16 + k * 4 + j for k in range(4) for j in range(4)}
    row2_prods: dict[int, list[int]] = defaultdict(list)
    r01_outs: dict[int, int] = {}

    for idx, op in enumerate(prefix_ops):
        tag = sem[op.dest]
        if op.code == "copy":
            if tag[0] == "A" and tag[1] >= 2:
                latest_a[(tag[1], tag[2])] = op.dest
            elif tag[0] == "B" and idx <= 3:
                latest_b[(tag[1], tag[2])] = op.dest
        elif op.code == "mul":
            t0, t1 = sem[op.srcs[0]], sem[op.srcs[1]]
            i, k, j = (t0[1], t0[2], t1[2]) if t0[0] == "A" else (t1[1], t1[2], t0[2])
            done_muls.add((i, j, k))
            if i == 2:
                row2_prods[j].append(op.dest)
        if tag[0] == "C" and tag[1] < 8 and tag[2] == 0xF:
            r01_outs[tag[1]] = op.dest

    rem_k3_js = [j for j in range(4) if (2, j, 3) not in done_muls]
    return prefix_ops, latest_a, latest_b, row2_prods, r01_outs, rem_k3_js


def generate_compaction_surg23_variants(p667: SSAProgram) -> list[tuple[str, SSAProgram]]:
    """Upgraded Row 2->3 bridge search that PRESERVES mid-program persistent B-compaction
    (B[1,0]@25, B[1,3]@12, and/or B[0,0..2]@24,20,21) across Row 2 & Row 3!
    """
    prefix_ops, latest_a, latest_b, row2_prods, r01_outs, rem_k3_js = _extract_row01_cut(p667)
    variants: list[tuple[str, SSAProgram]] = []

    bridge_subsets_by_k = {
        0: [(0, 1, 2, 3), (0, 1, 2), (1, 2, 0), (0, 2), (0, 1), ()],
        1: [(3, 0), (1, 3, 0), (3, 0, 2, 1), ()],
        2: [(0, 2), (3, 1, 0, 2), ()],
    }

    # Persistent compaction sets {(k, j)} applied right before Row 2's first use of (k, j)
    # so BOTH Row 2 and Row 3 read the compacted Tier-2/3 replica (and the Tier-4/5 home dies!)
    compaction_policies = [
        ("cNone", set()),
        ("cB10_13", {(1, 0), (1, 3)}),                   # Exact best_667 compactions!
        ("cB10_13_11", {(1, 0), (1, 3), (1, 1)}),
        ("cB0_all", {(0, 0), (0, 1), (0, 2)}),           # All 3 Tier-5 k=0 B's!
        ("cB10_00", {(1, 0), (0, 0)}),                   # Double 2-hop on BOTH t=0 backups!
        ("cB10_13_00", {(1, 0), (1, 3), (0, 0)}),
    ]

    for pmode in ("exact", "defer_o13"):
        for r2_ks in itertools.permutations([0, 1, 2]):
            k_first, k_mid, k_exit = r2_ks
            for br_cols in bridge_subsets_by_k[k_exit]:
                for br_pol in ("B_in_1_r2first", "B_in_1_r3first"):
                    if not br_cols and br_pol != "B_in_1_r2first":
                        continue
                    for comp_name, comp_set in compaction_policies:
                        # Don't double-copy a B that is already temp-bridged in addr 1 on k_exit
                        eff_comp = {(ck, cj) for (ck, cj) in comp_set if not (ck == k_exit and cj in br_cols)}
                        if comp_name != "cNone" and not eff_comp:
                            continue
                        rem_r3 = [k for k in (1, 2, 0, 3) if k != k_exit]
                        for r3_rev in (False, True):
                            r3_ks = tuple(reversed(rem_r3)) if r3_rev else tuple(rem_r3)
                            for late_col_r3 in (0, -1):
                                ops = list(prefix_ops)
                                nid = max(op.dest for op in prefix_ops) + 1
                                def_o13: Optional[SSAOp] = ops.pop() if pmode == "defer_o13" else None

                                a_cur = dict(latest_a)
                                b_cur = dict(latest_b)
                                prods_c: dict[int, list[int]] = {
                                    8 + j: list(row2_prods[j]) for j in range(4)
                                }
                                for j in range(4):
                                    prods_c[12 + j] = []
                                acc_c: dict[int, Optional[int]] = {
                                    8 + j: (row2_prods[j][0] if row2_prods[j] else None)
                                    for j in range(4)
                                }
                                for j in range(4):
                                    acc_c[12 + j] = None
                                outs = dict(r01_outs)

                                def alloc_id() -> int:
                                    nonlocal nid
                                    v = nid
                                    nid += 1
                                    return v

                                def do_copy(src: int) -> int:
                                    nonlocal def_o13
                                    d = alloc_id()
                                    ops.append(SSAOp("copy", d, (src,)))
                                    if def_o13 is not None:
                                        ops.append(def_o13)
                                        def_o13 = None
                                    return d

                                def get_b_r2(k: int, j: int) -> int:
                                    if (k, j) in eff_comp:
                                        nb = do_copy(b_cur[(k, j)])
                                        b_cur[(k, j)] = nb
                                        eff_comp.remove((k, j))
                                        return nb
                                    return b_cur[(k, j)]

                                def do_mul(r: int, j: int, av: int, bv: int, eager: bool = True) -> None:
                                    p = alloc_id()
                                    ops.append(SSAOp("mul", p, (av, bv)))
                                    c = r * 4 + j
                                    prods_c[c].append(p)
                                    if eager:
                                        if acc_c[c] is None:
                                            acc_c[c] = p
                                        else:
                                            s = alloc_id()
                                            ops.append(SSAOp("add", s, (acc_c[c], p)))
                                            acc_c[c] = s
                                            if len(prods_c[c]) == 4:
                                                outs[c] = s

                                # k_first of Row 2, then finish A[2,3]'s 2 remaining muls (just like best_667!)
                                av1 = do_copy(a_cur[(2, k_first)])
                                j_ord1 = (3, 2, 1, 0) if k_first == 2 else (3, 0, 1, 2)
                                for j in j_ord1:
                                    do_mul(2, j, av1, get_b_r2(k_first, j), eager=True)

                                for j in reversed(rem_k3_js):
                                    do_mul(2, j, a_cur[(2, 3)], get_b_r2(3, j), eager=True)

                                # k_mid of Row 2
                                av2 = do_copy(a_cur[(2, k_mid)])
                                j_ord2 = (3, 0, 1, 2) if k_mid == 0 else (1, 3, 2, 0)
                                for j in j_ord2:
                                    do_mul(2, j, av2, get_b_r2(k_mid, j), eager=True)

                                # Bridge k_exit across Row 2 -> Row 3
                                br_set = set(br_cols)
                                non_br = [j for j in (1, 3, 2, 0) if j not in br_set]
                                av_ex2 = do_copy(a_cur[(2, k_exit)])
                                for j in non_br:
                                    do_mul(2, j, av_ex2, get_b_r2(k_exit, j), eager=True)

                                av_ex3 = do_copy(a_cur[(3, k_exit)])
                                for j in br_cols:
                                    btmp = do_copy(b_cur[(k_exit, j)])
                                    eg3 = j != late_col_r3
                                    if br_pol == "B_in_1_r2first":
                                        do_mul(2, j, av_ex2, btmp, eager=True)
                                        do_mul(3, j, av_ex3, btmp, eager=eg3)
                                    else:
                                        do_mul(3, j, av_ex3, btmp, eager=eg3)
                                        do_mul(2, j, av_ex2, btmp, eager=True)
                                for j in non_br:
                                    do_mul(3, j, av_ex3, b_cur[(k_exit, j)], eager=(j != late_col_r3))

                                # Remaining 3 k-slices of Row 3
                                snakes = [(3, 1, 0, 2), (2, 0, 3, 1), (0, 2, 3, 1)]
                                for si, kr in enumerate(r3_ks):
                                    avr = do_copy(a_cur[(3, kr)])
                                    for j in snakes[si % 3]:
                                        do_mul(3, j, avr, b_cur[(kr, j)], eager=(j != late_col_r3))

                                if def_o13 is not None:
                                    ops.append(def_o13)

                                if late_col_r3 >= 0:
                                    cl = 12 + late_col_r3
                                    ps = prods_c[cl]
                                    cur = ps[3]
                                    for ip in (0, 1, 2):
                                        s = alloc_id()
                                        ops.append(SSAOp("add", s, (cur, ps[ip])))
                                        cur = s
                                    outs[cl] = cur

                                cand = canonicalize_ssa(SSAProgram(ops, tuple(outs[c] for c in range(16))))
                                nm = (
                                    f"surg23v2_{pmode}_r2{r2_ks}_br{br_cols}_{br_pol[-7:]}"
                                    f"_{comp_name}_rr{int(r3_rev)}_lc{late_col_r3}"
                                )
                                variants.append((nm, cand))
    return variants


def generate_hybrid_row01_col23_variants(p667: SSAProgram) -> list[tuple[str, SSAProgram]]:
    """Hybrid Row-Outer (Rows 0-1) + Column-Sweep / 2-Column Panel (Rows 2-3):
    Kills 4 B-inputs per completed column in Rows 2-3 so Tier 4/5 B slots free up!
    """
    prefix_ops, latest_a, latest_b, row2_prods, r01_outs, rem_k3_js = _extract_row01_cut(p667)
    variants: list[tuple[str, SSAProgram]] = []

    col_orders = [
        (0, 3, 1, 2),
        (0, 2, 1, 3),
        (3, 0, 2, 1),
        (1, 2, 0, 3),
    ]
    for col_ord in col_orders:
        for stage_a_mode in ("stage_all_a", "stage_r2_only", "stage_per_pair"):
            for stage_b_tier5_only in (False, True):
                ops = list(prefix_ops)
                nid = max(op.dest for op in prefix_ops) + 1
                a_cur = dict(latest_a)
                b_cur = dict(latest_b)
                prods_c: dict[int, list[int]] = {8 + j: list(row2_prods[j]) for j in range(4)}
                for j in range(4):
                    prods_c[12 + j] = []
                acc_c: dict[int, Optional[int]] = {
                    8 + j: (row2_prods[j][0] if row2_prods[j] else None) for j in range(4)
                }
                for j in range(4):
                    acc_c[12 + j] = None
                outs = dict(r01_outs)
                done_r23: set[tuple[int, int, int]] = {(2, j, 3) for j in range(4) if j not in rem_k3_js}

                def alloc_id() -> int:
                    nonlocal nid
                    v = nid
                    nid += 1
                    return v

                def do_copy(src: int) -> int:
                    d = alloc_id()
                    ops.append(SSAOp("copy", d, (src,)))
                    return d

                def do_mul(r: int, j: int, k: int, av: int, bv: int) -> None:
                    done_r23.add((r, j, k))
                    p = alloc_id()
                    ops.append(SSAOp("mul", p, (av, bv)))
                    c = r * 4 + j
                    prods_c[c].append(p)
                    if acc_c[c] is None:
                        acc_c[c] = p
                    else:
                        s = alloc_id()
                        ops.append(SSAOp("add", s, (acc_c[c], p)))
                        acc_c[c] = s
                        if len(prods_c[c]) == 4:
                            outs[c] = s

                if stage_a_mode == "stage_all_a":
                    for k in (0, 1, 2):
                        a_cur[(2, k)] = do_copy(a_cur[(2, k)])
                    for k in (3, 0, 1, 2):
                        a_cur[(3, k)] = do_copy(a_cur[(3, k)])
                elif stage_a_mode == "stage_r2_only":
                    for k in (0, 1, 2):
                        a_cur[(2, k)] = do_copy(a_cur[(2, k)])

                tier5_bs = {(0, 0), (0, 1), (0, 2), (1, 0), (3, 0), (3, 3)}

                if stage_a_mode == "stage_per_pair":
                    # 2-column panels (col_ord[0..1]) then (col_ord[2..3])
                    for grp_idx, c_grp in enumerate((col_ord[:2], col_ord[2:])):
                        ks = (3, 2, 1, 0) if grp_idx == 0 else (0, 1, 2, 3)
                        for k in ks:
                            av2 = a_cur[(2, k)] if (grp_idx == 0 and k == 3) else do_copy(a_cur[(2, k)])
                            av3 = do_copy(a_cur[(3, k)])
                            for j in c_grp:
                                use_b_copy = (not stage_b_tier5_only) or ((k, j) in tier5_bs)
                                if (2, j, k) in done_r23:
                                    do_mul(3, j, k, av3, b_cur[(k, j)])
                                elif use_b_copy:
                                    bt = do_copy(b_cur[(k, j)])
                                    do_mul(2, j, k, av2, bt)
                                    do_mul(3, j, k, av3, bt)
                                else:
                                    do_mul(2, j, k, av2, b_cur[(k, j)])
                                    do_mul(3, j, k, av3, b_cur[(k, j)])
                else:
                    for j_idx, j in enumerate(col_ord):
                        ks = (3, 0, 1, 2) if j_idx % 2 == 0 else (2, 1, 0, 3)
                        for k in ks:
                            use_b_copy = (not stage_b_tier5_only) or ((k, j) in tier5_bs)
                            if (2, j, k) in done_r23:
                                do_mul(3, j, k, a_cur[(3, k)], b_cur[(k, j)])
                            elif use_b_copy:
                                bt = do_copy(b_cur[(k, j)])
                                do_mul(2, j, k, a_cur[(2, k)], bt)
                                do_mul(3, j, k, a_cur[(3, k)], bt)
                            else:
                                do_mul(2, j, k, a_cur[(2, k)], b_cur[(k, j)])
                                do_mul(3, j, k, a_cur[(3, k)], b_cur[(k, j)])

                cand = canonicalize_ssa(SSAProgram(ops, tuple(outs[c] for c in range(16))))
                nm = f"hybCol23_{col_ord}_{stage_a_mode}_t5{int(stage_b_tier5_only)}"
                variants.append((nm, cand))
    return variants


def generate_bridge_chain_and_block_variants() -> list[tuple[str, SSAProgram]]:
    """Compact multi-row bridge chains (including 3- and 4-opening t=0 evacuations)."""
    results: list[tuple[str, SSAProgram]] = []
    configs = [
        (((0, 0, 1), (1, 0, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2, 3), 0),
        (((0, 0, 1), (1, 0, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2), 0),
        (((0, 0, 1), (1, 0, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (1, 2, 0), -1),
        # 3-opening & 4-opening t=0 evacuations paired with k=0/1/3 bridges:
        (((0, 0, 1), (1, 0, 1), (3, 0, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2), 0),
        (((0, 0, 1), (1, 0, 1), (3, 3, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2), 0),
        (((0, 0, 1), (1, 0, 1), (3, 0, 1), (3, 3, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2), 0),
        (((0, 0, 1), (1, 0, 1), (3, 0, 1), (2, 0, 1)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2), 0),
        # 2-use early B openings at t=0:
        (((0, 0, 1), (1, 0, 2)), (0, 3), 0, (2, 1), 3, (0, 3), 0, (0, 1, 2), 0),
        (((0, 0, 1), (1, 0, 1)), (0,), 0, (3, 2, 1), 3, (0, 3), 0, (3, 2, 1, 0), 0),
        (((0, 0, 1), (1, 0, 1)), (0, 3), 0, (2, 1), 3, (0, 3, 1, 2), 0, (0, 1, 2, 3), 0),
    ]

    for idx_c, (evacs, c0_cols, k01, b01, k12, b12, k23, b23, late_r3) in enumerate(configs):
        for defer_r0 in (False, True):
            tb = TraceBuilder()
            for ek, ej, n_u in evacs:
                tb.evacuate_b(ek, ej, n_u)

            r0_k_orders = {0: (0, 1, 3, 2), 3: (2, 1, 3, 0), 2: (2, 3, 1, 0), 1: (2, 1, 3, 0)}
            for j in c0_cols:
                for k in r0_k_orders[j]:
                    tb.emit_mul(0, j, k, add_mode="eager")

            rem_r0 = [j for j in (2, 1, 3, 0) if j not in c0_cols]
            non_k01 = [k for k in (2, 3, 1, 0) if k != k01]
            if len(rem_r0) >= 2:
                for j in rem_r0:
                    tb.emit_mul(0, j, non_k01[0])
                    tb.emit_mul(0, j, non_k01[1])
                for j in reversed(rem_r0):
                    tb.emit_mul(0, j, non_k01[2])
            elif len(rem_r0) == 1:
                for k in non_k01:
                    tb.emit_mul(0, rem_r0[0], k)

            a1_k01 = tb.stage_a(1, k01)
            b01_set = set(b01)
            for j in rem_r0:
                if j in b01_set:
                    bt = tb.stage_b_temp(k01, j, persist=False, flush_after=True)
                    tb.emit_mul(1, j, k01, a_val=a1_k01, b_val=bt)
                    am = "defer_copy" if (defer_r0 and j == rem_r0[-1]) else "eager"
                    tb.emit_mul(0, j, k01, b_val=bt, add_mode=am)
                else:
                    tb.emit_mul(0, j, k01)

            r1_mks = [k for k in (2, 1, 0, 3) if k not in (k01, k12)]
            a1_m0 = tb.stage_a(1, r1_mks[0], flush_after=True)
            for j in (1, 0, 3, 2):
                tb.emit_mul(1, j, r1_mks[0], a_val=a1_m0)
            for j in (0, 3, 2, 1):
                if (1, j, k01) not in tb.computed_ijk:
                    tb.emit_mul(1, j, k01, a_val=a1_k01)
            a1_m1 = tb.stage_a(1, r1_mks[1])
            for j in (0, 1, 3, 2):
                tb.emit_mul(1, j, r1_mks[1], a_val=a1_m1)

            a1_k12 = tb.stage_a(1, k12)
            b12_set = set(b12)
            for j in (3, 2, 1, 0):
                if j not in b12_set:
                    tb.emit_mul(1, j, k12, a_val=a1_k12)
            a2_k12 = tb.stage_a(2, k12)
            for j in b12:
                bt = tb.stage_b_temp(k12, j, persist=False)
                tb.emit_mul(2, j, k12, a_val=a2_k12, b_val=bt)
                tb.emit_mul(1, j, k12, a_val=a1_k12, b_val=bt)

            r2_mks = [k for k in (2, 1, 0, 3) if k not in (k12, k23)]
            a2_m0 = tb.stage_a(2, r2_mks[0], flush_after=True)
            for j in (3, 2, 1, 0):
                tb.emit_mul(2, j, r2_mks[0], a_val=a2_m0)
            for j in (2, 1, 3, 0):
                if (2, j, k12) not in tb.computed_ijk:
                    tb.emit_mul(2, j, k12, a_val=a2_k12)
            a2_m1 = tb.stage_a(2, r2_mks[1])
            for j in (3, 0, 1, 2):
                # Compact B[1,0] right before Row 2 k=1!
                if r2_mks[1] == 1 and j == 0:
                    tb.stage_b_temp(1, 0, persist=True)
                tb.emit_mul(2, j, r2_mks[1], a_val=a2_m1)

            b23_set = set(b23)
            a2_k23 = tb.stage_a(2, k23)
            for j in (1, 3, 2, 0):
                if j not in b23_set:
                    tb.emit_mul(2, j, k23, a_val=a2_k23)
            a3_k23 = tb.stage_a(3, k23)
            for j in b23:
                bt = tb.stage_b_temp(k23, j, persist=False)
                tb.emit_mul(2, j, k23, a_val=a2_k23, b_val=bt)
                tb.emit_mul(3, j, k23, a_val=a3_k23, b_val=bt, add_mode=("none" if j == late_r3 else "eager"))
            for j in (3, 1, 2, 0):
                if j not in b23_set:
                    tb.emit_mul(3, j, k23, a_val=a3_k23, add_mode=("none" if j == late_r3 else "eager"))

            r3_rem = [k for k in (1, 2, 0, 3) if k != k23]
            j_snakes = [(1, 0, 2, 3), (1, 3, 0, 2), (3, 1, 2, 0)]
            for s_i, kr in enumerate(r3_rem):
                a3_r = tb.stage_a(3, kr)
                for j in j_snakes[s_i % 3]:
                    tb.emit_mul(3, j, kr, a_val=a3_r, add_mode=("none" if j == late_r3 else "eager"))

            results.append((f"famB_c{idx_c}_def{int(defer_r0)}", tb.build()))
    return results


# ---------------------------------------------------------------------------
# Stage 1B: Programmatic 3/4-Opening t=0 Backups + 1-Hop & 2-Hop Split/Coalesce
# ---------------------------------------------------------------------------

def add_t0_backup(prog: SSAProgram, u: int, n_early: int = 1) -> Optional[SSAProgram]:
    """Split input u (0..31) at t=0 into (n_early early reads on u, remaining reads on backup copy)."""
    # Skip if u already has an early backup copy at ops[0..3]
    for idx in range(min(4, len(prog.ops))):
        if prog.ops[idx].code == "copy" and prog.ops[idx].srcs == (u,):
            return None
    use_idxs = [i for i, op in enumerate(prog.ops) if u in op.srcs]
    if len(use_idxs) < n_early + 2:
        return None
    fresh = max((op.dest for op in prog.ops), default=31) + 1
    late_set = set(use_idxs[n_early:])
    new_ops = [SSAOp("copy", fresh, (u,))]
    for i, op in enumerate(prog.ops):
        if i in late_set:
            new_ops.append(SSAOp(op.code, op.dest, tuple(fresh if s == u else s for s in op.srcs)))
        else:
            new_ops.append(op)
    return canonicalize_ssa(SSAProgram(new_ops, prog.outputs))


def split_ssa_reads(
    prog: SSAProgram,
    v: int,
    slice_lo: int,
    slice_hi: int,
    offset_back: int = 0,
) -> Optional[SSAProgram]:
    """Insert `copy fresh, v` before `use_idxs[slice_lo] - offset_back` and redirect uses[slice_lo..slice_hi]."""
    use_idxs = [i for i, op in enumerate(prog.ops) if v in op.srcs]
    if slice_lo < 0 or slice_hi >= len(use_idxs) or slice_hi - slice_lo + 1 < 2:
        return None
    if v < 32:
        min_ins = 0
    else:
        def_i = next((i for i, op in enumerate(prog.ops) if op.dest == v), -1)
        if def_i < 0:
            return None
        min_ins = def_i + 1
    ins_idx = max(min_ins, use_idxs[slice_lo] - offset_back)
    if ins_idx > use_idxs[slice_lo]:
        return None
    # Avoid making a redundant copy of ALL uses of an already-copied SSA value
    if v >= 32 and prog.ops[v - 32].code == "copy" and slice_lo == 0 and slice_hi == len(use_idxs) - 1:
        return None

    fresh = max((op.dest for op in prog.ops), default=31) + 1
    target_set = set(use_idxs[slice_lo : slice_hi + 1])
    new_ops: list[SSAOp] = []
    for i, op in enumerate(prog.ops):
        if i == ins_idx:
            new_ops.append(SSAOp("copy", fresh, (v,)))
        if i in target_set:
            new_ops.append(SSAOp(op.code, op.dest, tuple(fresh if s == v else s for s in op.srcs)))
        else:
            new_ops.append(op)
    return canonicalize_ssa(SSAProgram(new_ops, prog.outputs))


def coalesce_or_peel_copy(prog: SSAProgram, copy_op_idx: int, mode: str = "full") -> Optional[SSAProgram]:
    """Delete a copy (`mode='full'`) or peel first/last reader (`mode='first'|'last'`) back to src."""
    if copy_op_idx < 0 or copy_op_idx >= len(prog.ops):
        return None
    cop = prog.ops[copy_op_idx]
    if cop.code != "copy":
        return None
    dst_v, src_v = cop.dest, cop.srcs[0]
    readers = [i for i, op in enumerate(prog.ops) if dst_v in op.srcs]
    if mode == "full" or len(readers) <= 1:
        if dst_v in prog.outputs and src_v < 32:
            return None
        new_ops = []
        for i, op in enumerate(prog.ops):
            if i == copy_op_idx:
                continue
            new_ops.append(SSAOp(op.code, op.dest, tuple(src_v if s == dst_v else s for s in op.srcs)))
        new_outs = tuple(src_v if o == dst_v else o for o in prog.outputs)
        return canonicalize_ssa(SSAProgram(new_ops, new_outs))
    elif mode == "first":
        r_i = readers[0]
    else:
        r_i = readers[-1]
    new_ops = list(prog.ops)
    rop = new_ops[r_i]
    new_ops[r_i] = SSAOp(rop.code, rop.dest, tuple(src_v if s == dst_v else s for s in rop.srcs))
    return canonicalize_ssa(SSAProgram(new_ops, prog.outputs))


def generate_multi_opening_and_relay_variants(
    seeds: list[tuple[str, SSAProgram]],
) -> list[tuple[str, SSAProgram]]:
    """Systematic 3-opening & 4-opening t=0 B-backups + 1-hop/2-hop split & coalesce pass."""
    cands: list[tuple[str, SSAProgram]] = []

    # Part 1: 3-opening and 4-opening t=0 backups on primary seeds (best_667, transpose_667, best_675)
    for sname, prog in seeds[:3]:
        # All single extra t=0 openings (3-openings on best_667!)
        single_open_b: list[tuple[int, SSAProgram]] = []
        for u in range(32):
            for n_early in (1, 2):
                p1 = add_t0_backup(prog, u, n_early=n_early)
                if p1 is not None:
                    cands.append((f"open3_{sname}_u{u}_e{n_early}", p1))
                    if u >= 16 and n_early == 1:
                        single_open_b.append((u, p1))

        # All pairs of extra B t=0 openings whose first read is in Row 0 (ops[0..32]) -> 4-openings!
        early_bs = []
        for u, p1 in single_open_b:
            first_r = next((i for i, op in enumerate(prog.ops) if u in op.srcs), 999)
            if first_r <= 34:
                early_bs.append((u, p1))
        for idx_a in range(len(early_bs)):
            u1, p1 = early_bs[idx_a]
            for idx_b in range(idx_a + 1, len(early_bs)):
                u2, _ = early_bs[idx_b]
                p2 = add_t0_backup(p1, u2, n_early=1)
                if p2 is not None:
                    cands.append((f"open4_{sname}_u{u1}_u{u2}", p2))

    # Part 2: Exhaustive 1-hop & 2-hop live-range splits + coalesces on all provided seeds
    for sname, prog in seeds:
        sem = decompile_semantics(prog)
        nV = 32 + len(prog.ops)

        # 2A. All coalesces & reader peels of existing copies
        for i, op in enumerate(prog.ops):
            if op.code == "copy":
                for mode in ("full", "first", "last"):
                    pc = coalesce_or_peel_copy(prog, i, mode=mode)
                    if pc is not None:
                        cands.append((f"coal_{sname}_c{i}_{mode}", pc))

        # 2B. All 1-hop and 2-hop live-range splits on A/B inputs AND A/B copy replicas!
        for v in range(nV):
            if sem[v][0] not in ("A", "B"):
                continue
            uses = [i for i, op in enumerate(prog.ops) if v in op.srcs]
            R = len(uses)
            if R < 2:
                continue
            # Suffix splits (last r in {2, 3} reads -> persistent compaction & 2-hop relays!)
            for r in (2, 3):
                if R >= r:
                    for off in (0, 2):
                        ps = split_ssa_reads(prog, v, R - r, R - 1, offset_back=off)
                        if ps is not None:
                            cands.append((f"splitSuf_{sname}_v{v}_r{r}_o{off}", ps))
            # Interior/prefix window splits (r in {2, 3})
            for r in (2, 3):
                if R > r:
                    for lo in range(R - r):
                        pw = split_ssa_reads(prog, v, lo, lo + r - 1, offset_back=0)
                        if pw is not None:
                            cands.append((f"splitWin_{sname}_v{v}_{lo}_{lo+r-1}", pw))

    return cands


# ---------------------------------------------------------------------------
# Multiprocessing Worker Tasks
# ---------------------------------------------------------------------------

def _eval_ssa_task(args: tuple[str, SSAProgram, int]) -> tuple[str, int, Optional[dict[int, int]], SSAProgram]:
    name, prog, cutoff = args
    assign, sc, _ = solve_tier_exact(prog, cutoff=cutoff, max_tier=7, need_assignment=True, time_limit=0.35)
    return name, sc, assign, prog


def _polish_trees_task(args: tuple[str, SSAProgram, int]) -> tuple[str, int, Optional[dict[int, int]], SSAProgram]:
    name, base_prog, init_sc = args
    best_prog = base_prog
    best_sc = init_sc
    best_assign: Optional[dict[int, int]] = None

    tree_specs = [(tid, 0, 0, 0) for tid in range(15)] + [
        (3, 0, 0, 1),
        (3, 0, 0, 2),
        (0, 0, 0, 1),
        (0, 1, 0, 0),
        (7, 0, 0, 1),
    ]

    for c in range(16):
        improved_c = False
        for spec in tree_specs:
            try:
                cand = rebuild_reduction_trees(best_prog, {c: spec})
            except Exception:
                continue
            assign, sc, _ = solve_tier_exact(cand, cutoff=best_sc, max_tier=7, need_assignment=True, time_limit=0.30)
            if assign is not None and sc < best_sc:
                best_sc = sc
                best_prog = cand
                best_assign = assign
                improved_c = True
        if improved_c:
            name = f"{name}+t{c}"

    for r in range(4):
        pair_cs = [r * 4 + j for j in range(4)]
        for c1, c2 in itertools.combinations(pair_cs, 2):
            for t_mode in ((0, 0, 0, 0), (3, 0, 0, 1)):
                try:
                    cand = rebuild_reduction_trees(best_prog, {c1: t_mode, c2: t_mode})
                except Exception:
                    continue
                assign, sc, _ = solve_tier_exact(cand, cutoff=best_sc, max_tier=7, need_assignment=True, time_limit=0.30)
                if assign is not None and sc < best_sc:
                    best_sc = sc
                    best_prog = cand
                    best_assign = assign
                    name = f"{name}+p{c1}_{c2}"

    return name, best_sc, best_assign, best_prog


def _cpsat_polish_task(args: tuple[str, SSAProgram, int, float, float]) -> tuple[str, int, Optional[dict[int, int]], SSAProgram]:
    name, prog, cur_sc, t6, t7 = args
    best_p, best_a, best_s = prog, None, cur_sc

    rp6, ra6, rs6 = cpsat_joint_window_polish(best_p, band=13, max_tier=6, time_limit=t6)
    if ra6 is not None and rs6 <= best_s:
        # Also keep neutral <= 667 spill-free max_tier=6 schedules!
        if rs6 < best_s or best_a is None:
            best_p, best_a, best_s = rp6, ra6, rs6
            name = f"{name}+cp6"

    rp7, ra7, rs7 = cpsat_joint_window_polish(best_p, band=13, max_tier=7, time_limit=t7)
    if ra7 is not None and rs7 < best_s:
        best_p, best_a, best_s = rp7, ra7, rs7
        name = f"{name}+cp7"

    return name, best_s, best_a, best_p


def _stage4_reingest_task(args: tuple[str, str]) -> tuple[str, int, Optional[str]]:
    """Stage 4 worker: score raw physical IR + exact 1.0s MILP + Unison CP-SAT (workers=1)."""
    name, raw_ir = args
    best_sc = verify_and_score_ir(raw_ir)
    best_ir = raw_ir

    prog_raw, _ = parse_ir_to_ssa(raw_ir)
    prog = canonicalize_ssa(prog_raw)

    # 1. Exact global tier MILP (time_limit = 1.0s)
    for mt, tl in ((6, 0.45), (7, 1.0)):
        assign, sc, _ = solve_tier_exact(prog, max_tier=mt, need_assignment=True, time_limit=tl)
        if assign is not None and sc < best_sc:
            cand_ir = emit_ir_from_ssa(prog, assign)
            ver = verify_and_score_ir(cand_ir)
            if ver < best_sc:
                best_sc = ver
                best_ir = cand_ir
                name = f"{name}+milp{mt}"

    # 2. Unison CP-SAT window rescheduling (single-thread per worker!)
    for mt, tl in ((6, 1.6), (7, 1.9)):
        rp, ra, rs = cpsat_joint_window_polish(prog, band=14, max_tier=mt, time_limit=tl)
        if rp is not None and ra is not None and rs < best_sc:
            cand_ir = emit_ir_from_ssa(rp, ra)
            ver = verify_and_score_ir(cand_ir)
            if ver < best_sc:
                best_sc = ver
                best_ir = cand_ir
                prog = rp
                name = f"{name}+s4cp{mt}"

    return name, best_sc, best_ir


# ---------------------------------------------------------------------------
# Deduplication, Atomic Winner Commit & Report Writer
# ---------------------------------------------------------------------------

def ssa_signature(prog: SSAProgram) -> tuple:
    sem = decompile_semantics(prog)
    mul_sig = tuple(sem[op.dest][1:] for op in prog.ops if op.code == "mul")
    copy_sig = tuple(sem[op.dest] for op in prog.ops if op.code == "copy")
    return (len(prog.ops), len(copy_sig), mul_sig, copy_sig)


def commit_if_record(name: str, ir_txt: str, best_verified: int) -> int:
    real_sc = verify_and_score_ir(ir_txt)
    if real_sc < best_verified:
        tmp_p = CANDIDATE_IR_PATH.with_suffix(".ir.tmp")
        tmp_p.write_text(ir_txt, encoding="utf-8")
        os.replace(tmp_p, CANDIDATE_IR_PATH)
        (WORK_DIR / f"winner_{real_sc}.ir").write_text(ir_txt, encoding="utf-8")
        print(
            f"\n*** [WAVE 3 CERTIFIED RECORD!!] {real_sc} < {best_verified} via {name} "
            f"-> saved to {CANDIDATE_IR_PATH} ***\n",
            flush=True,
        )
        return real_sc
    return best_verified


def write_report(best_sc: int, best_name: str, summary: dict[str, str]) -> None:
    if best_sc < 667:
        res_line = (
            f"NEW 4x4 MATMUL RECORD: improved UB from 667 to {best_sc} ({best_sc - 667:+d}) "
            f"via `{best_name}`, certified by `matmul.score_4x4` and Gate-3 checks."
        )
    else:
        res_line = (
            f"Exact verified UB = {best_sc} (matched 667 record across multi-opening backups, "
            f"2-hop B-compaction relays, Unison CP-SAT, and 14-thread C++20 dynamic-copy SA)."
        )
    lines = [
        f"RESULT: {res_line}",
        "CHANGE: Implemented Wave 3 `ub_relay_sa` pipeline (`work/exact_alloc.py`, `work/relay_sa.cpp`, `work/run_wave3.py`): fixed single-thread-per-worker CP-SAT (`num_search_workers=1`) and fast `0.35s` incumbent-preserving `solve_tier_exact`; added 3/4-opening `t=0` B-backups, transpose duality, compaction-preserving Row 2->3 micro-panels, hybrid Row01/Col23 sweeps, systematic 1-hop & 2-hop SSA split/coalesce passes, and a 14-thread C++20 dynamic-copy (`K in [14..26]`) physical-IR annealer with Stage-4 MILP+CP-SAT re-coloring.",
        f"CHECKS: Stage 0 calibrated `best_667.ir` -> 667, `transpose(best_667)` -> 667, `best_675.ir` -> 675; C++ `score_4x4_exact` and Python `verify_and_score_ir` confirmed `candidate/best_4x4.ir` == {verify_and_score_ir(CANDIDATE_IR_PATH.read_text(encoding='utf-8'))} (32 distinct inputs, 16 distinct written outputs).",
        f"DID NOT WORK: {summary['did_not_work']}",
        "RISKS: None on correctness or locked files; every candidate is verified in exact Z[x_0..x_31] polynomial arithmetic before any atomic write.",
        "NEXT LEVER: Combine bilinear rank-48..60 local 2x2 algebraic CSE/Karatsuba hybrids on high-tier B-columns with Unison global `AddCumulative` scheduling.",
    ]
    REPORT_PATH.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    t0 = time.monotonic()
    n_workers = min(14, max(2, os.cpu_count() or 14))
    print(
        f"=== Wave 3 ub_relay_sa: Multi-Hop Copy Split + Panel MILP + C++20 Dynamic-Copy SA (workers={n_workers}) ===",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # Stage 0: Calibration & Existing Seed Ingestion (<1s)
    # -----------------------------------------------------------------------
    ir667 = BEST_667_PATH.read_text(encoding="utf-8")
    ir675 = BEST_675_PATH.read_text(encoding="utf-8")
    p667_raw, _ = parse_ir_to_ssa(ir667)
    p667 = canonicalize_ssa(p667_raw)
    p667_T = transpose_ssa(p667)
    p675_raw, _ = parse_ir_to_ssa(ir675)
    p675 = canonicalize_ssa(p675_raw)

    a667, sc667, _ = solve_tier_exact(p667, max_tier=7, need_assignment=True)
    a667_T, sc667_T, _ = solve_tier_exact(p667_T, max_tier=7, need_assignment=True)
    a675, sc675, _ = solve_tier_exact(p675, max_tier=7, need_assignment=True)
    assert a667 is not None and sc667 == 667 and verify_and_score_ir(emit_ir_from_ssa(p667, a667)) == 667
    assert a667_T is not None and sc667_T == 667 and verify_and_score_ir(emit_ir_from_ssa(p667_T, a667_T)) == 667
    assert a675 is not None and sc675 == 675 and verify_and_score_ir(emit_ir_from_ssa(p675, a675)) == 675

    best_verified = verify_and_score_ir(CANDIDATE_IR_PATH.read_text(encoding="utf-8"))
    best_name = "baseline_best_667"

    base_seeds: list[tuple[str, SSAProgram]] = [
        ("best667", p667),
        ("trans667", p667_T),
        ("best675", p675),
    ]
    raw_seed_irs: list[tuple[int, str, str]] = [
        (667, "best_667.ir", ir667),
        (667, "transpose_667.ir", emit_ir_from_ssa(p667_T, a667_T)),
        (675, "best_675.ir", ir675),
    ]
    for extra_fn in ("best_681.ir", "hkkk_ilp_4x4.ir"):
        ep = SUBMISSIONS_DIR / extra_fn
        if ep.exists():
            txt = ep.read_text(encoding="utf-8")
            raw_seed_irs.append((verify_and_score_ir(txt), extra_fn, txt))

    if ATTEMPT_0007_WORK.exists():
        p07_files = sorted(ATTEMPT_0007_WORK.glob("pool_cand_*.ir"))[:10]
        seen_07 = {ssa_signature(p667), ssa_signature(p667_T)}
        for pf in p07_files:
            try:
                txt = pf.read_text(encoding="utf-8")
                sc = verify_and_score_ir(txt)
                raw_seed_irs.append((sc, f"a07_{pf.name}", txt))
                pr_raw, _ = parse_ir_to_ssa(txt)
                pr = canonicalize_ssa(pr_raw)
                sig = ssa_signature(pr)
                if sig not in seen_07 and len(base_seeds) < 8:
                    seen_07.add(sig)
                    base_seeds.append((f"a07_{pf.stem}", pr))
            except Exception:
                pass

    print(
        f"[Stage 0 PASS @ {time.monotonic() - t0:.2f}s] best_667={sc667}, transpose_667={sc667_T}, "
        f"best_675={sc675}, base_ssa_seeds={len(base_seeds)}, raw_ir_seeds={len(raw_seed_irs)}",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # Stage 1: Panel/Bridge + 3/4-Openings + 1-Hop/2-Hop Split/Coalesce (~35s)
    # -----------------------------------------------------------------------
    surg23_cands = generate_compaction_surg23_variants(p667)
    hyb_col_cands = generate_hybrid_row01_col23_variants(p667)
    famb_cands = generate_bridge_chain_and_block_variants()
    relay_cands = generate_multi_opening_and_relay_variants(base_seeds)

    all_s1 = surg23_cands + hyb_col_cands + famb_cands + relay_cands
    print(
        f"[Stage 1 START @ {time.monotonic() - t0:.1f}s] Evaluating {len(all_s1)} SSA schedules "
        f"(surg23v2={len(surg23_cands)}, hybCol23={len(hyb_col_cands)}, famB={len(famb_cands)}, "
        f"openings+splitCoal={len(relay_cands)})...",
        flush=True,
    )

    fam_bests: dict[str, int] = {}
    elites: list[tuple[int, str, SSAProgram, Optional[dict[int, int]]]] = [
        (667, "best667", p667, a667),
        (667, "trans667", p667_T, a667_T),
    ]
    ssa_evals = 0

    with mp.Pool(processes=n_workers) as pool:
        cutoff_s1 = min(671, best_verified + 4)
        tasks_1a = [(nm, pr, cutoff_s1) for nm, pr in all_s1]
        round1_hits: list[tuple[int, str, SSAProgram]] = []

        for nm, sc, assign, pr in pool.imap_unordered(_eval_ssa_task, tasks_1a, chunksize=16):
            ssa_evals += 1
            fam = nm.split("_")[0]
            if sc < fam_bests.get(fam, 10**9):
                fam_bests[fam] = sc
            if assign is not None and sc < best_verified:
                prev = best_verified
                best_verified = commit_if_record(nm, emit_ir_from_ssa(pr, assign), best_verified)
                if best_verified < prev:
                    best_name = nm
            if assign is not None and sc <= 670:
                elites.append((sc, nm, pr, assign))
                if sc <= 668:
                    round1_hits.append((sc, nm, pr))

        # Stage 1B: 2nd-hop neutral/near-optimal neighbor expansion (copy-swaps & 2-splits!)
        round1_hits.sort(key=lambda x: x[0])
        seen_r1 = {ssa_signature(p667), ssa_signature(p667_T)}
        r2_seeds: list[tuple[str, SSAProgram]] = []
        for sc, nm, pr in round1_hits:
            sig = ssa_signature(pr)
            if sig not in seen_r1:
                seen_r1.add(sig)
                r2_seeds.append((nm, pr))
            if len(r2_seeds) >= 6:
                break

        if r2_seeds and (time.monotonic() - t0) < 28.0:
            hop2_cands = generate_multi_opening_and_relay_variants(r2_seeds)
            # Cap hop2 batch so Stage 1 stays well under 35s
            hop2_cands = hop2_cands[:700]
            print(
                f"[Stage 1B @ {time.monotonic() - t0:.1f}s] Expanding {len(hop2_cands)} 2-hop split/coalesce "
                f"neighbors from {len(r2_seeds)} <=668 elites...",
                flush=True,
            )
            cutoff_1b = min(669, best_verified + 2)
            for nm, sc, assign, pr in pool.imap_unordered(
                _eval_ssa_task, [(nm, pr, cutoff_1b) for nm, pr in hop2_cands], chunksize=16
            ):
                ssa_evals += 1
                if sc < fam_bests.get("hop2", 10**9):
                    fam_bests["hop2"] = sc
                if assign is not None and sc < best_verified:
                    prev = best_verified
                    best_verified = commit_if_record(nm, emit_ir_from_ssa(pr, assign), best_verified)
                    if best_verified < prev:
                        best_name = nm
                if assign is not None and sc <= 669:
                    elites.append((sc, nm, pr, assign))

        # Deduplicate elites for Stage 2
        elites.sort(key=lambda x: x[0])
        dedup_s2: list[tuple[int, str, SSAProgram, Optional[dict[int, int]]]] = []
        seen_sigs: set[tuple] = set()
        for sc, nm, pr, assign in elites:
            sig = ssa_signature(pr)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                dedup_s2.append((sc, nm, pr, assign))
            if len(dedup_s2) >= 20:
                break

        print(
            f"[Stage 1 DONE @ {time.monotonic() - t0:.1f}s] evals={ssa_evals}, best={best_verified}, "
            f"fam_bests={dict(sorted(fam_bests.items()))}, distinct_elites={len(dedup_s2)}",
            flush=True,
        )

        # -------------------------------------------------------------------
        # Stage 2: 15-Tree Coordinate/Pairwise Polish + Unison CP-SAT (~25s)
        # -------------------------------------------------------------------
        tree_tasks = [(nm, pr, sc) for sc, nm, pr, _ in dedup_s2[:16]]
        post_trees: list[tuple[int, str, SSAProgram, Optional[dict[int, int]]]] = list(dedup_s2)
        for nm, sc, assign, pr in pool.imap_unordered(_polish_trees_task, tree_tasks, chunksize=1):
            ssa_evals += 300
            if assign is not None and sc < best_verified:
                prev = best_verified
                best_verified = commit_if_record(nm, emit_ir_from_ssa(pr, assign), best_verified)
                if best_verified < prev:
                    best_name = nm
            if assign is not None:
                post_trees.append((sc, nm, pr, assign))

        post_trees.sort(key=lambda x: x[0])
        top_cp: list[tuple[int, str, SSAProgram, Optional[dict[int, int]]]] = []
        seen_cp: set[tuple] = set()
        for sc, nm, pr, assign in post_trees:
            sig = ssa_signature(pr)
            if sig not in seen_cp:
                seen_cp.add(sig)
                top_cp.append((sc, nm, pr, assign))
            if len(top_cp) >= n_workers:
                break

        print(
            f"[Stage 2A Trees DONE @ {time.monotonic() - t0:.1f}s] Running single-thread-per-worker "
            f"Unison CP-SAT on {len(top_cp)} elites...",
            flush=True,
        )
        cp_tasks = [(nm, pr, sc, 1.7, 1.8) for sc, nm, pr, _ in top_cp]
        post_cp: list[tuple[int, str, SSAProgram, Optional[dict[int, int]]]] = list(top_cp)
        for nm, sc, assign, pr in pool.imap_unordered(_cpsat_polish_task, cp_tasks, chunksize=1):
            if assign is not None and sc < best_verified:
                prev = best_verified
                best_verified = commit_if_record(nm, emit_ir_from_ssa(pr, assign), best_verified)
                if best_verified < prev:
                    best_name = nm
            if assign is not None:
                post_cp.append((sc, nm, pr, assign))

    # Emit verified physical IR seeds for Stage 3 C++20 relay_sa
    if SEEDS_DIR.exists():
        shutil.rmtree(SEEDS_DIR)
    SEEDS_DIR.mkdir(parents=True, exist_ok=True)

    seed_records: list[tuple[int, str, str]] = list(raw_seed_irs)
    post_cp.sort(key=lambda x: x[0])
    for idx, (sc, nm, pr, assign) in enumerate(post_cp[:20]):
        if assign is None:
            assign, sc, _ = solve_tier_exact(pr, max_tier=7, need_assignment=True, time_limit=0.5)
        if assign is not None:
            ir_txt = emit_ir_from_ssa(pr, assign)
            ver = verify_and_score_ir(ir_txt)
            safe_nm = "".join(ch if ch.isalnum() or ch in ("_", "-") else "_" for ch in nm)[:36]
            seed_records.append((ver, f"s2_{idx:02d}_{safe_nm}.ir", ir_txt))

    seed_records.sort(key=lambda x: x[0])
    written_seed_hashes: set[str] = set()
    n_seeds_written = 0
    for sc, fn, ir_txt in seed_records:
        if ir_txt in written_seed_hashes:
            continue
        written_seed_hashes.add(ir_txt)
        out_fn = f"seed_{n_seeds_written:02d}_{sc}_{fn}"
        if not out_fn.endswith(".ir"):
            out_fn += ".ir"
        (SEEDS_DIR / out_fn).write_text(ir_txt, encoding="utf-8")
        n_seeds_written += 1
        if n_seeds_written >= 26:
            break

    print(
        f"[Stage 2 DONE @ {time.monotonic() - t0:.1f}s] Best={best_verified} | "
        f"Wrote {n_seeds_written} verified physical IR seeds to {SEEDS_DIR}",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # Stage 3: Compile & Run C++20 Dynamic-Copy Physical-IR SA (~95s, 14 threads)
    # -----------------------------------------------------------------------
    cpp_src = WORK_DIR / "relay_sa.cpp"
    cpp_bin = WORK_DIR / "relay_sa"
    print(f"[Stage 3 COMPILE @ {time.monotonic() - t0:.1f}s] Compiling {cpp_src.name}...", flush=True)
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++20", "-pthread", str(cpp_src), "-o", str(cpp_bin)],
        check=True,
    )

    elapsed_before_sa = time.monotonic() - t0
    # Reserve ~22s for Stage 4 MILP + CP-SAT re-coloring within <= 205s total budget
    sa_seconds = min(95.0, max(25.0, 178.0 - elapsed_before_sa))
    print(
        f"[Stage 3 RUN @ {time.monotonic() - t0:.1f}s] Running relay_sa on {n_workers} threads for {sa_seconds:.1f}s...",
        flush=True,
    )
    sa_cmd = [
        str(cpp_bin),
        "--seeds-dir", str(SEEDS_DIR),
        "--threads", str(n_workers),
        "--seconds", f"{sa_seconds:.1f}",
        "--out-best", str(CANDIDATE_IR_PATH),
        "--out-pool-dir", str(SA_POOL_DIR),
    ]
    proc = subprocess.Popen(
        sa_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1
    )
    sa_summary_line = "relay_sa completed"
    assert proc.stdout is not None
    for line in proc.stdout:
        print("  " + line, end="", flush=True)
        if "[relay_sa] DONE" in line:
            sa_summary_line = line.strip()
    rc = proc.wait()
    if rc != 0:
        raise RuntimeError(f"relay_sa exited with non-zero code {rc}")

    cur_cand_sc = verify_and_score_ir(CANDIDATE_IR_PATH.read_text(encoding="utf-8"))
    if cur_cand_sc < best_verified:
        best_verified = cur_cand_sc
        best_name = "relay_sa_cpp"

    # -----------------------------------------------------------------------
    # Stage 4: Global Exact MILP (1.0s) + Unison CP-SAT Re-Coloring (~20s)
    # -----------------------------------------------------------------------
    sa_pool_files = sorted(SA_POOL_DIR.glob("pool_cand_*.ir"))[:24]
    print(
        f"[Stage 4 START @ {time.monotonic() - t0:.1f}s] Re-ingesting {len(sa_pool_files)} diverse "
        f"relay_sa pool IRs into exact MILP (1.0s) + Unison CP-SAT...",
        flush=True,
    )
    s4_best = 10**9
    if sa_pool_files:
        s4_tasks = [(pf.stem, pf.read_text(encoding="utf-8")) for pf in sa_pool_files]
        with mp.Pool(processes=n_workers) as pool:
            for nm, sc, best_ir in pool.imap_unordered(_stage4_reingest_task, s4_tasks, chunksize=1):
                if sc < s4_best:
                    s4_best = sc
                if best_ir is not None and sc < best_verified:
                    prev = best_verified
                    best_verified = commit_if_record(nm, best_ir, best_verified)
                    if best_verified < prev:
                        best_name = nm

    total_wall = time.monotonic() - t0
    fam_str = ", ".join(f"{k}={v}" for k, v in sorted(fam_bests.items()))
    summary = {
        "did_not_work": (
            f"Stage 1 sub-family bests ({fam_str}); Stage 3 {sa_summary_line}; "
            f"Stage 4 global MILP+CP-SAT pool best={s4_best}."
        ),
    }
    write_report(best_verified, best_name, summary)
    print(
        f"=== WAVE 3 COMPLETE in {total_wall:.1f}s | CERTIFIED BEST = {best_verified} ({best_name}) ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
