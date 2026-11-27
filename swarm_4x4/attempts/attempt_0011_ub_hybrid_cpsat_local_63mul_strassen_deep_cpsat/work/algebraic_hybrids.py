#!/usr/bin/env python3
"""Local Algebraic Rank-Reduction Hybrids for 4x4 Matrix Multiplication (v0 IR):
  (a) Family H1: 1-block 63-mul Winograd-Strassen (7 muls instead of 8 on a late 2x2x2 block)
  (b) Family H2: Shared-A 2-block 62-mul Winograd-Strassen (A pre-adds S1..S4 shared across
      BOTH 2x2 B-blocks) + Transpose Shared-B 2-block 62-mul Winograd-Strassen
  (c) Family H3: Double Shared-A 4-block 60-mul Winograd-Strassen across all of Rows 2..3
  (d) Family H4: Local non-bilinear degree-<=2 Winograd-1968 inner-product hybrids
      (63-mul 2x2x3, 62-mul 2x2x4, 60-mul CSE-summed 2-pair Rows 2..3, 56-mul 4x2x4)
  (e) Family H5: Full 2-level 49-mul recursive Winograd-Strassen (register-locality DFS order
      + input staging variants)

Every generated SSAProgram is verified symbolically via `matmul.score_4x4` and scored under
exact `2t-1` per-tier HiGHS LP/MILP (`solve_tier_exact`) + optional Unison CP-SAT polish.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import itertools
import sys
from collections import defaultdict
from pathlib import Path
from typing import Optional

WORK_DIR = Path(__file__).resolve().parent
ATTEMPT_DIR = WORK_DIR.parent
SWARM_DIR = ATTEMPT_DIR.parent.parent
REPO_ROOT = SWARM_DIR.parent
A0009_WORK = (
    ATTEMPT_DIR.parent
    / "attempt_0009_ub_relay_sa_multi_hop_copy_split_panel_milp"
    / "work"
)

for p in (str(WORK_DIR), str(A0009_WORK), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import matmul  # noqa: E402
from exact_alloc import (  # noqa: E402
    SSAOp,
    SSAProgram,
    canonicalize_ssa,
    cpsat_joint_window_polish,
    decompile_semantics,
    emit_ir_from_ssa,
    parse_ir_to_ssa,
    solve_tier_exact,
    transpose_ssa,
    verify_and_score_ir,
)


class HybridSSABuilder:
    def __init__(self, init_ops: Optional[list[SSAOp]] = None) -> None:
        self.ops: list[SSAOp] = list(init_ops) if init_ops else []
        self.next_id: int = max((op.dest for op in self.ops), default=31) + 1

    def emit(self, code: str, *srcs: int) -> int:
        dst = self.next_id
        self.next_id += 1
        self.ops.append(SSAOp(code, dst, tuple(srcs)))
        return dst

    def copy(self, s: int) -> int:
        return self.emit("copy", s)

    def add(self, a: int, b: int) -> int:
        return self.emit("add", a, b)

    def sub(self, a: int, b: int) -> int:
        return self.emit("sub", a, b)

    def mul(self, a: int, b: int) -> int:
        return self.emit("mul", a, b)


def emit_winograd_a_pre(
    b: HybridSSABuilder, a00: int, a01: int, a10: int, a11: int
) -> tuple[int, int, int, int]:
    """4 scalar add/sub ops for Winograd-Strassen A-block precomputation.
    Reads: a00 (2), a01 (1), a10 (2), a11 (1).
    Later mul reads: a00 (+1 per B-block), a01 (+1 per B-block), a10 (0!), a11 (+1 per B-block).
    """
    s1 = b.add(a10, a11)  # a10 + a11
    s2 = b.sub(s1, a00)   # a10 + a11 - a00
    s3 = b.sub(a00, a10)  # a00 - a10
    s4 = b.sub(a01, s2)   # a00 + a01 - a10 - a11
    return s1, s2, s3, s4


def emit_winograd_block_with_a_pre(
    b: HybridSSABuilder,
    a00: int,
    a01: int,
    a11: int,
    s1: int,
    s2: int,
    s3: int,
    s4: int,
    b00: int,
    b01: int,
    b10: int,
    b11: int,
    acc: Optional[dict[tuple[int, int], int]] = None,
) -> dict[tuple[int, int], int]:
    """Low-register-pressure interleaved schedule for 4 B-pre ops + 7 muls + 7 post-adds.
    Computes:
      p00 = a00*b00 + a01*b10
      p01 = a00*b01 + a01*b11
      p10 = a10*b00 + a11*b10
      p11 = a10*b01 + a11*b11
    If `acc` has an existing accumulator for (u, w), accumulates immediately so `p_uw` dies in 1 step!
    """
    out: dict[tuple[int, int], int] = {}

    def finish(uw: tuple[int, int], val: int) -> None:
        if acc is not None and uw in acc and acc[uw] is not None:
            out[uw] = b.add(acc[uw], val)
        else:
            out[uw] = val

    # Interleave T-temporaries with M-products so at most ONE T_i is live at a time!
    t1 = b.sub(b01, b00)       # b01 - b00
    t2 = b.sub(b11, t1)        # b00 - b01 + b11
    m5 = b.mul(s1, t1)         # t1 dies!
    m6 = b.mul(s2, t2)
    t4 = b.sub(b10, t2)        # b10 - b00 + b01 - b11; t2 dies!

    m1 = b.mul(a00, b00)
    u2 = b.add(m1, m6)         # m6 dies!
    m2 = b.mul(a01, b10)
    p00 = b.add(m1, m2)        # m1, m2 die!
    finish((0, 0), p00)

    u4 = b.add(u2, m5)         # m5 dies!
    m3 = b.mul(s4, b11)
    p01 = b.add(u4, m3)        # m3 dies!
    finish((0, 1), p01)

    t3 = b.sub(b11, b01)
    m7 = b.mul(s3, t3)         # t3 dies!
    u3 = b.add(u2, m7)         # u2 dies!
    p11 = b.add(u4, m7)        # u4, m7 die!
    finish((1, 1), p11)

    m4 = b.mul(a11, t4)        # t4 dies!
    p10 = b.add(u3, m4)        # u3, m4 die!
    finish((1, 0), p10)

    return out


def extract_best667_row01_prefix(p667: SSAProgram):
    """Extract the exact 69-op Row 0..1 completion prefix of best_667.
    At step 69:
      - All 8 outputs of Rows 0..1 (c = 0..7) are 100% complete!
      - In Row 2, ONLY two products have been computed: (2, 0, 3) [C[2,0], k=3] and (2, 3, 3) [C[2,3], k=3],
        and A[2,3] is already staged in a Tier-2 slot!
      - In Row 3, ZERO products have been computed!
    """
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
    a_cur: dict[tuple[int, int], int] = {(i, k): i * 4 + k for i in range(4) for k in range(4)}
    b_cur: dict[tuple[int, int], int] = {(k, j): 16 + k * 4 + j for k in range(4) for j in range(4)}
    acc_r23: dict[tuple[int, int], Optional[int]] = {
        (r, j): None for r in (2, 3) for j in range(4)
    }
    r01_outs: dict[int, int] = {}

    for idx, op in enumerate(prefix_ops):
        tag = sem[op.dest]
        if op.code == "copy":
            if tag[0] == "A" and tag[1] >= 2:
                a_cur[(tag[1], tag[2])] = op.dest
            elif tag[0] == "B" and idx <= 3:
                b_cur[(tag[1], tag[2])] = op.dest
        elif op.code == "mul":
            t0, t1 = sem[op.srcs[0]], sem[op.srcs[1]]
            i, k, j = (t0[1], t0[2], t1[2]) if t0[0] == "A" else (t1[1], t1[2], t0[2])
            done_muls.add((i, j, k))
            if i >= 2:
                assert acc_r23[(i, j)] is None
                acc_r23[(i, j)] = op.dest
        if tag[0] == "C" and tag[1] < 8 and tag[2] == 0xF:
            r01_outs[tag[1]] = op.dest

    return prefix_ops, a_cur, b_cur, acc_r23, r01_outs, done_muls


# ---------------------------------------------------------------------------
# Family H1: 1-Block 63-mul Winograd-Strassen on Late Row 2..3 Micro-Blocks
# ---------------------------------------------------------------------------

def generate_family_h1_63mul(p667: SSAProgram) -> list[tuple[str, SSAProgram]]:
    """Replace ONE 2x2x2 micro-block (R=(r0,r1) perm of (2,3), K=(k0,k1), J=(j0,j1))
    with 7-mul Winograd-Strassen while keeping the other 24 products of Rows 2..3 classical
    (with best_667's B[1,0]/B[1,3] compactions and A-staging). Total = 63 muls.
    """
    prefix_ops, a_init, b_init, acc_init, r01_outs, done_init = extract_best667_row01_prefix(p667)
    cands: list[tuple[str, SSAProgram]] = []

    k_pairs = list(itertools.combinations(range(4), 2))
    j_pairs = list(itertools.combinations(range(4), 2))

    for k0_raw, k1_raw in k_pairs:
        for j0_raw, j1_raw in j_pairs:
            # Skip if best_667 prefix already computed one of the 8 products in this block
            if any((r, j, k) in done_init for r in (2, 3) for k in (k0_raw, k1_raw) for j in (j0_raw, j1_raw)):
                continue
            for r_ord in ((2, 3), (3, 2)):
                for k_ord in ((k0_raw, k1_raw), (k1_raw, k0_raw)):
                    for j_ord in ((j0_raw, j1_raw), (j1_raw, j0_raw)):
                        for when in ("before_cls", "after_cls"):
                            for stage_b11 in (False, True):
                                bld = HybridSSABuilder(prefix_ops)
                                a_cur = dict(a_init)
                                b_cur = dict(b_init)
                                acc = dict(acc_init)
                                done = set(done_init)

                                # Apply best_667 persistent B-compaction on (1,3) and (1,0)
                                b_cur[(1, 3)] = bld.copy(b_cur[(1, 3)])
                                b_cur[(1, 0)] = bld.copy(b_cur[(1, 0)])

                                r0, r1 = r_ord
                                k0, k1 = k_ord
                                j0, j1 = j_ord
                                blk_triples = {
                                    (r, j, k)
                                    for r in (r0, r1)
                                    for k in (k0, k1)
                                    for j in (j0, j1)
                                }

                                def run_classical_rem() -> None:
                                    # Finish remaining k=3 on Row 2 first using already-staged A[2,3]
                                    for j in (2, 1, 0, 3):
                                        if (2, j, 3) not in done and (2, j, 3) not in blk_triples:
                                            p = bld.mul(a_cur[(2, 3)], b_cur[(3, j)])
                                            acc[(2, j)] = p if acc[(2, j)] is None else bld.add(acc[(2, j)], p)
                                            done.add((2, j, 3))
                                    for r in (2, 3):
                                        ks_seq = (2, 0, 1, 3) if r == 2 else (1, 2, 0, 3)
                                        for k in ks_seq:
                                            rem_js = [
                                                j for j in (3, 2, 1, 0)
                                                if (r, j, k) not in done and (r, j, k) not in blk_triples
                                            ]
                                            if not rem_js:
                                                continue
                                            # Stage A[r,k] only if needed >= 3 times total (including Winograd block if after)
                                            w_uses = 0
                                            if when == "after_cls" and r in (r0, r1) and k in (k0, k1):
                                                if (r, k) == (r0, k0):
                                                    w_uses = 3
                                                else:
                                                    w_uses = 2
                                            av = a_cur[(r, k)]
                                            if (r, k) != (2, 3) and (len(rem_js) + w_uses >= 3):
                                                av = bld.copy(av)
                                                a_cur[(r, k)] = av
                                            for j in rem_js:
                                                p = bld.mul(av, b_cur[(k, j)])
                                                acc[(r, j)] = p if acc[(r, j)] is None else bld.add(acc[(r, j)], p)
                                                done.add((r, j, k))

                                def run_winograd_1blk() -> None:
                                    # If running before classical, pre-stage A[r,k] that will also be read twice classically
                                    for r in (r0, r1):
                                        for k in (k0, k1):
                                            if (r, k) != (2, 3) and when == "before_cls":
                                                # Total reads across Winograd (2 or 3) + 2 classical cols = 4 or 5 -> stage!
                                                a_cur[(r, k)] = bld.copy(a_cur[(r, k)])
                                    b11_v = bld.copy(b_cur[(k1, j1)]) if stage_b11 else b_cur[(k1, j1)]
                                    s1, s2, s3, s4 = emit_winograd_a_pre(
                                        bld,
                                        a_cur[(r0, k0)],
                                        a_cur[(r0, k1)],
                                        a_cur[(r1, k0)],
                                        a_cur[(r1, k1)],
                                    )
                                    sub_acc = {
                                        (0, 0): acc[(r0, j0)],
                                        (0, 1): acc[(r0, j1)],
                                        (1, 0): acc[(r1, j0)],
                                        (1, 1): acc[(r1, j1)],
                                    }
                                    res = emit_winograd_block_with_a_pre(
                                        bld,
                                        a_cur[(r0, k0)],
                                        a_cur[(r0, k1)],
                                        a_cur[(r1, k1)],
                                        s1, s2, s3, s4,
                                        b_cur[(k0, j0)],
                                        b_cur[(k0, j1)],
                                        b_cur[(k1, j0)],
                                        b11_v,
                                        acc=sub_acc,
                                    )
                                    acc[(r0, j0)] = res[(0, 0)]
                                    acc[(r0, j1)] = res[(0, 1)]
                                    acc[(r1, j0)] = res[(1, 0)]
                                    acc[(r1, j1)] = res[(1, 1)]
                                    done.update(blk_triples)

                                if when == "before_cls":
                                    run_winograd_1blk()
                                    run_classical_rem()
                                else:
                                    run_classical_rem()
                                    run_winograd_1blk()

                                outs = [
                                    r01_outs[c] if c < 8 else acc[(c // 4, c % 4)]
                                    for c in range(16)
                                ]
                                prog = canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))
                                name = f"H1_63m_r{r0}{r1}_k{k0}{k1}_j{j0}{j1}_{when}_sb{int(stage_b11)}"
                                cands.append((name, prog))
    return cands


# ---------------------------------------------------------------------------
# Family H2: Shared-A 2-Block 62-mul Winograd-Strassen (+ Shared-B Transpose)
# ---------------------------------------------------------------------------

def generate_family_h2_62mul(p667: SSAProgram) -> list[tuple[str, SSAProgram]]:
    """Shared-A 2-block Winograd-Strassen on R=(r0,r1) perm of (2,3) and K=(k0,k1):
    Computes S1..S4 on A_{R,K} ONCE and reuses S1..S4 across BOTH 2x2 B-blocks J0 and J1!
    Total muls = 64 - 2 = 62. Also emits transpose_ssa (Shared-B 2-block 62-mul!).
    """
    prefix_ops, a_init, b_init, acc_init, r01_outs, done_init = extract_best667_row01_prefix(p667)
    cands: list[tuple[str, SSAProgram]] = []

    col_partitions = [
        ((0, 1), (2, 3)),
        ((0, 2), (1, 3)),
        ((0, 3), (1, 2)),
    ]

    # Valid K pairs untouched by Row 2 in prefix: (0, 1), (0, 2), (1, 2)
    for k0_raw, k1_raw in ((0, 1), (0, 2), (1, 2)):
        for r_ord in ((2, 3), (3, 2)):
            for k_ord in ((k0_raw, k1_raw), (k1_raw, k0_raw)):
                for j0_pair, j1_pair in col_partitions:
                    # Order each pair so cheaper B lands in 3-read b11 slot
                    for flip_j in (False, True):
                        jp_a = (j0_pair[1], j0_pair[0]) if flip_j else j0_pair
                        jp_b = (j1_pair[1], j1_pair[0]) if flip_j else j1_pair
                        for a_stage_pol in ("none", "a00_only", "a00_a01_a11"):
                            for when in ("after_cls", "before_cls"):
                                bld = HybridSSABuilder(prefix_ops)
                                a_cur = dict(a_init)
                                b_cur = dict(b_init)
                                acc = dict(acc_init)
                                done = set(done_init)

                                b_cur[(1, 3)] = bld.copy(b_cur[(1, 3)])
                                b_cur[(1, 0)] = bld.copy(b_cur[(1, 0)])

                                r0, r1 = r_ord
                                k0, k1 = k_ord
                                kc = [k for k in (2, 0, 1, 3) if k not in (k0, k1)]

                                def run_cls() -> None:
                                    for j in (2, 1, 0, 3):
                                        if (2, j, 3) not in done and 3 in kc:
                                            p = bld.mul(a_cur[(2, 3)], b_cur[(3, j)])
                                            acc[(2, j)] = p if acc[(2, j)] is None else bld.add(acc[(2, j)], p)
                                            done.add((2, j, 3))
                                    for r in (2, 3):
                                        for k in kc:
                                            rem_js = [j for j in (3, 2, 1, 0) if (r, j, k) not in done]
                                            if not rem_js:
                                                continue
                                            av = a_cur[(r, k)]
                                            if (r, k) != (2, 3):
                                                av = bld.copy(av)
                                            for j in rem_js:
                                                p = bld.mul(av, b_cur[(k, j)])
                                                acc[(r, j)] = p if acc[(r, j)] is None else bld.add(acc[(r, j)], p)
                                                done.add((r, j, k))

                                def run_shared_a_2blk() -> None:
                                    # Note: a10 is ONLY read TWICE total (in S1, S3), so NEVER stage a10!
                                    a00 = bld.copy(a_cur[(r0, k0)]) if a_stage_pol in ("a00_only", "a00_a01_a11") else a_cur[(r0, k0)]
                                    a01 = bld.copy(a_cur[(r0, k1)]) if a_stage_pol == "a00_a01_a11" else a_cur[(r0, k1)]
                                    a10 = a_cur[(r1, k0)]
                                    a11 = bld.copy(a_cur[(r1, k1)]) if a_stage_pol == "a00_a01_a11" else a_cur[(r1, k1)]
                                    s1, s2, s3, s4 = emit_winograd_a_pre(bld, a00, a01, a10, a11)
                                    for jx, jy in (jp_a, jp_b):
                                        sub_acc = {
                                            (0, 0): acc[(r0, jx)],
                                            (0, 1): acc[(r0, jy)],
                                            (1, 0): acc[(r1, jx)],
                                            (1, 1): acc[(r1, jy)],
                                        }
                                        res = emit_winograd_block_with_a_pre(
                                            bld, a00, a01, a11, s1, s2, s3, s4,
                                            b_cur[(k0, jx)], b_cur[(k0, jy)], b_cur[(k1, jx)], b_cur[(k1, jy)],
                                            acc=sub_acc,
                                        )
                                        acc[(r0, jx)] = res[(0, 0)]
                                        acc[(r0, jy)] = res[(0, 1)]
                                        acc[(r1, jx)] = res[(1, 0)]
                                        acc[(r1, jy)] = res[(1, 1)]

                                if when == "after_cls":
                                    run_cls()
                                    run_shared_a_2blk()
                                else:
                                    run_shared_a_2blk()
                                    run_cls()

                                outs = [
                                    r01_outs[c] if c < 8 else acc[(c // 4, c % 4)]
                                    for c in range(16)
                                ]
                                prog = canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))
                                base_name = f"H2_62m_r{r0}{r1}_k{k0}{k1}_j{jp_a[0]}{jp_a[1]}_{a_stage_pol}_{when}"
                                cands.append((base_name, prog))
                                cands.append((base_name + "_transB", transpose_ssa(prog)))

    # Also test K=(2,3) and K=(0,3) on clean full Row01 -> Row23 cut (rollback the 2 Row-2 muls in prefix!)
    sem667 = decompile_semantics(p667)
    pure_r01_ops: list[SSAOp] = []
    for op in p667.ops:
        tag = sem667[op.dest]
        if tag[0] == "A" and tag[1] >= 2:
            continue
        if tag[0] == "C" and tag[1] >= 8:
            continue
        pure_r01_ops.append(op)
        if sum(1 for o in pure_r01_ops if sem667[o.dest] == ("C", sem667[o.dest][1], 0xF) and sem667[o.dest][1] < 8) == 8:
            break
    # Map pure_r01_outs & b_cur
    r01_pure_outs = {sem667[op.dest][1]: op.dest for op in pure_r01_ops if sem667[op.dest][0] == "C" and sem667[op.dest][1] < 8 and sem667[op.dest][2] == 0xF}
    b_pure = {(k, j): 16 + k * 4 + j for k in range(4) for j in range(4)}
    for idx, op in enumerate(pure_r01_ops[:4]):
        if op.code == "copy" and sem667[op.dest][0] == "B":
            b_pure[(sem667[op.dest][1], sem667[op.dest][2])] = op.dest

    for k_ord in ((0, 3), (3, 0), (2, 3), (3, 2)):
        for r_ord in ((2, 3), (3, 2)):
            for jp_a, jp_b in col_partitions:
                for a_stage_pol in ("none", "a00_only"):
                    bld = HybridSSABuilder(pure_r01_ops)
                    b_cur = dict(b_pure)
                    b_cur[(1, 3)] = bld.copy(b_cur[(1, 3)])
                    b_cur[(1, 0)] = bld.copy(b_cur[(1, 0)])
                    acc: dict[tuple[int, int], Optional[int]] = {(r, j): None for r in (2, 3) for j in range(4)}
                    r0, r1 = r_ord
                    k0, k1 = k_ord
                    kc = [k for k in (1, 2, 0, 3) if k not in (k0, k1)]
                    for r in (2, 3):
                        for k in kc:
                            av = bld.copy(r * 4 + k)
                            for j in (3, 2, 1, 0):
                                p = bld.mul(av, b_cur[(k, j)])
                                acc[(r, j)] = p if acc[(r, j)] is None else bld.add(acc[(r, j)], p)
                    a00 = bld.copy(r0 * 4 + k0) if a_stage_pol == "a00_only" else (r0 * 4 + k0)
                    a01 = r0 * 4 + k1
                    a10 = r1 * 4 + k0
                    a11 = r1 * 4 + k1
                    s1, s2, s3, s4 = emit_winograd_a_pre(bld, a00, a01, a10, a11)
                    for jx, jy in (jp_a, jp_b):
                        sub_acc = {
                            (0, 0): acc[(r0, jx)], (0, 1): acc[(r0, jy)],
                            (1, 0): acc[(r1, jx)], (1, 1): acc[(r1, jy)],
                        }
                        res = emit_winograd_block_with_a_pre(
                            bld, a00, a01, a11, s1, s2, s3, s4,
                            b_cur[(k0, jx)], b_cur[(k0, jy)], b_cur[(k1, jx)], b_cur[(k1, jy)],
                            acc=sub_acc,
                        )
                        acc[(r0, jx)], acc[(r0, jy)] = res[(0, 0)], res[(0, 1)]
                        acc[(r1, jx)], acc[(r1, jy)] = res[(1, 0)], res[(1, 1)]
                    outs = [r01_pure_outs[c] if c < 8 else acc[(c // 4, c % 4)] for c in range(16)]
                    prog = canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))
                    nm = f"H2_62m_pure_r{r0}{r1}_k{k0}{k1}_j{jp_a[0]}{jp_a[1]}_{a_stage_pol}"
                    cands.append((nm, prog))
                    cands.append((nm + "_transB", transpose_ssa(prog)))

    return cands


# ---------------------------------------------------------------------------
# Family H3: Double Shared-A 4-Block 60-mul Winograd-Strassen on Rows 2..3
# ---------------------------------------------------------------------------

def generate_family_h3_60mul(p667: SSAProgram) -> list[tuple[str, SSAProgram]]:
    """Rows 0..1 classical (32 muls) + Rows 2..3 via TWO Shared-A 2-block Winograd-Strassen
    passes (28 muls) = 60 muls total!
    """
    sem667 = decompile_semantics(p667)
    pure_r01_ops: list[SSAOp] = []
    for op in p667.ops:
        tag = sem667[op.dest]
        if (tag[0] == "A" and tag[1] >= 2) or (tag[0] == "C" and tag[1] >= 8):
            continue
        pure_r01_ops.append(op)
        if sum(1 for o in pure_r01_ops if sem667[o.dest][0] == "C" and sem667[o.dest][1] < 8 and sem667[o.dest][2] == 0xF) == 8:
            break
    r01_outs = {sem667[op.dest][1]: op.dest for op in pure_r01_ops if sem667[op.dest][0] == "C" and sem667[op.dest][1] < 8 and sem667[op.dest][2] == 0xF}
    b_pure = {(k, j): 16 + k * 4 + j for k in range(4) for j in range(4)}
    for op in pure_r01_ops[:4]:
        if op.code == "copy" and sem667[op.dest][0] == "B":
            b_pure[(sem667[op.dest][1], sem667[op.dest][2])] = op.dest

    cands: list[tuple[str, SSAProgram]] = []
    k_splits = [((1, 2), (0, 3)), ((0, 1), (2, 3)), ((0, 2), (1, 3))]
    for kp0, kp1 in k_splits:
        for r0, r1 in ((2, 3), (3, 2)):
            for stage_a00 in (False, True):
                bld = HybridSSABuilder(pure_r01_ops)
                b_cur = dict(b_pure)
                b_cur[(1, 3)] = bld.copy(b_cur[(1, 3)])
                b_cur[(1, 0)] = bld.copy(b_cur[(1, 0)])
                acc: dict[tuple[int, int], Optional[int]] = {(r, j): None for r in (2, 3) for j in range(4)}
                for k0, k1 in (kp0, kp1):
                    a00 = bld.copy(r0 * 4 + k0) if stage_a00 else (r0 * 4 + k0)
                    a01 = r0 * 4 + k1
                    a10 = r1 * 4 + k0
                    a11 = r1 * 4 + k1
                    s1, s2, s3, s4 = emit_winograd_a_pre(bld, a00, a01, a10, a11)
                    for jx, jy in ((1, 3), (2, 0)):
                        sub_acc = {
                            (0, 0): acc[(r0, jx)], (0, 1): acc[(r0, jy)],
                            (1, 0): acc[(r1, jx)], (1, 1): acc[(r1, jy)],
                        }
                        res = emit_winograd_block_with_a_pre(
                            bld, a00, a01, a11, s1, s2, s3, s4,
                            b_cur[(k0, jx)], b_cur[(k0, jy)], b_cur[(k1, jx)], b_cur[(k1, jy)],
                            acc=sub_acc,
                        )
                        acc[(r0, jx)], acc[(r0, jy)] = res[(0, 0)], res[(0, 1)]
                        acc[(r1, jx)], acc[(r1, jy)] = res[(1, 0)], res[(1, 1)]
                outs = [r01_outs[c] if c < 8 else acc[(c // 4, c % 4)] for c in range(16)]
                prog = canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))
                cands.append((f"H3_60m_k{kp0[0]}{kp0[1]}_{kp1[0]}{kp1[1]}_r{r0}{r1}_sa{int(stage_a00)}", prog))
    return cands


# ---------------------------------------------------------------------------
# Family H4: Local Non-Bilinear Degree-<=2 Winograd-1968 Inner-Product Hybrids
# ---------------------------------------------------------------------------

def generate_family_h4_waksman_winograd68(p667: SSAProgram) -> list[tuple[str, SSAProgram]]:
    """Non-bilinear degree-<=2 Winograd (1968) local inner-product hybrids:
      (a_i0 + b_1j)*(a_i1 + b_0j) - a_i0*a_i1 - b_0j*b_1j
    Tests:
      - 63-mul (2x2x3 block on Rows 2..3: 11 muls vs 12)
      - 62-mul (2x2x4 block on Rows 2..3: 14 muls vs 16)
      - 60-mul CSE-summed 2-pair Rows 2..3 (alpha_0+alpha_1 and beta_0+beta_1 shared: 28 muls vs 32)
    """
    prefix_ops, a_init, b_init, acc_init, r01_outs, done_init = extract_best667_row01_prefix(p667)
    cands: list[tuple[str, SSAProgram]] = []

    for k0, k1 in ((0, 1), (0, 2), (1, 2)):
        for j_sub_name, j_cols in (("3col_63m", (0, 1, 2)), ("4col_62m", (0, 1, 2, 3))):
            for stage_ab in (False, True):
                bld = HybridSSABuilder(prefix_ops)
                a_cur = dict(a_init)
                b_cur = dict(b_init)
                acc = dict(acc_init)
                done = set(done_init)

                b_cur[(1, 3)] = bld.copy(b_cur[(1, 3)])
                b_cur[(1, 0)] = bld.copy(b_cur[(1, 0)])

                blk = {(r, j, k) for r in (2, 3) for k in (k0, k1) for j in j_cols}
                # Classical part first
                for j in (2, 1, 0, 3):
                    if (2, j, 3) not in done and (2, j, 3) not in blk:
                        p = bld.mul(a_cur[(2, 3)], b_cur[(3, j)])
                        acc[(2, j)] = p if acc[(2, j)] is None else bld.add(acc[(2, j)], p)
                        done.add((2, j, 3))
                for r in (2, 3):
                    for k in (2, 0, 1, 3):
                        rem_js = [j for j in (3, 2, 1, 0) if (r, j, k) not in done and (r, j, k) not in blk]
                        if not rem_js:
                            continue
                        av = bld.copy(a_cur[(r, k)]) if ((r, k) != (2, 3) and len(rem_js) >= 3) else a_cur[(r, k)]
                        for j in rem_js:
                            p = bld.mul(av, b_cur[(k, j)])
                            acc[(r, j)] = p if acc[(r, j)] is None else bld.add(acc[(r, j)], p)
                            done.add((r, j, k))

                # Winograd-1968 block on R=(2,3), K=(k0,k1), J=j_cols
                alpha: dict[int, int] = {}
                av0_map: dict[int, int] = {}
                av1_map: dict[int, int] = {}
                for r in (2, 3):
                    av0 = bld.copy(a_cur[(r, k0)]) if stage_ab else a_cur[(r, k0)]
                    av1 = bld.copy(a_cur[(r, k1)]) if stage_ab else a_cur[(r, k1)]
                    av0_map[r], av1_map[r] = av0, av1
                    alpha[r] = bld.mul(av0, av1)

                for j in j_cols:
                    bv0 = b_cur[(k0, j)]
                    bv1 = b_cur[(k1, j)]
                    beta_j = bld.mul(bv0, bv1)
                    for r in (2, 3):
                        u = bld.add(av0_map[r], bv1)
                        v = bld.add(av1_map[r], bv0)
                        m = bld.mul(u, v)
                        d1 = bld.sub(m, alpha[r])
                        p_ij = bld.sub(d1, beta_j)
                        acc[(r, j)] = p_ij if acc[(r, j)] is None else bld.add(acc[(r, j)], p_ij)

                outs = [r01_outs[c] if c < 8 else acc[(c // 4, c % 4)] for c in range(16)]
                prog = canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))
                cands.append((f"H4_win68_{j_sub_name}_k{k0}{k1}_st{int(stage_ab)}", prog))

    # 60-mul CSE-summed 2-pair Winograd-1968 across all of Rows 2..3
    sem667 = decompile_semantics(p667)
    pure_r01_ops = []
    for op in p667.ops:
        tag = sem667[op.dest]
        if (tag[0] == "A" and tag[1] >= 2) or (tag[0] == "C" and tag[1] >= 8):
            continue
        pure_r01_ops.append(op)
        if sum(1 for o in pure_r01_ops if sem667[o.dest][0] == "C" and sem667[o.dest][1] < 8 and sem667[o.dest][2] == 0xF) == 8:
            break
    r01_pure_outs = {sem667[op.dest][1]: op.dest for op in pure_r01_ops if sem667[op.dest][0] == "C" and sem667[op.dest][1] < 8 and sem667[op.dest][2] == 0xF}
    b_pure = {(k, j): 16 + k * 4 + j for k in range(4) for j in range(4)}
    for op in pure_r01_ops[:4]:
        if op.code == "copy" and sem667[op.dest][0] == "B":
            b_pure[(sem667[op.dest][1], sem667[op.dest][2])] = op.dest

    bld = HybridSSABuilder(pure_r01_ops)
    b_cur = dict(b_pure)
    b_cur[(1, 3)] = bld.copy(b_cur[(1, 3)])
    b_cur[(1, 0)] = bld.copy(b_cur[(1, 0)])
    a_staged = {(r, k): bld.copy(r * 4 + k) for r in (2, 3) for k in range(4)}
    alpha_sum = {}
    for r in (2, 3):
        al0 = bld.mul(a_staged[(r, 0)], a_staged[(r, 1)])
        al1 = bld.mul(a_staged[(r, 2)], a_staged[(r, 3)])
        alpha_sum[r] = bld.add(al0, al1)
    outs23 = {}
    for j in (1, 3, 2, 0):
        be0 = bld.mul(b_cur[(0, j)], b_cur[(1, j)])
        be1 = bld.mul(b_cur[(2, j)], b_cur[(3, j)])
        beta_sum = bld.add(be0, be1)
        for r in (2, 3):
            u0 = bld.add(a_staged[(r, 0)], b_cur[(1, j)])
            v0 = bld.add(a_staged[(r, 1)], b_cur[(0, j)])
            m0 = bld.mul(u0, v0)
            u1 = bld.add(a_staged[(r, 2)], b_cur[(3, j)])
            v1 = bld.add(a_staged[(r, 3)], b_cur[(2, j)])
            m1 = bld.mul(u1, v1)
            ms = bld.add(m0, m1)
            d1 = bld.sub(ms, alpha_sum[r])
            outs23[(r, j)] = bld.sub(d1, beta_sum)
    outs = [r01_pure_outs[c] if c < 8 else outs23[(c // 4, c % 4)] for c in range(16)]
    cands.append(("H4_win68_60m_CSE_rows23", canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))))
    return cands


# ---------------------------------------------------------------------------
# Family H5: Full 2-Level 49-mul Recursive Winograd-Strassen
# ---------------------------------------------------------------------------

def generate_family_h5_49mul_2level() -> list[tuple[str, SSAProgram]]:
    """Full 2-level 49-mul recursive Winograd-Strassen on 4x4 (49 muls + 165 add/sub = 214 ops)
    scheduled in low-register DFS block order, with and without input staging copies.
    """
    cands: list[tuple[str, SSAProgram]] = []

    def mat_add(bld: HybridSSABuilder, X: list[int], Y: list[int]) -> list[int]:
        return [bld.add(x, y) for x, y in zip(X, Y)]

    def mat_sub(bld: HybridSSABuilder, X: list[int], Y: list[int]) -> list[int]:
        return [bld.sub(x, y) for x, y in zip(X, Y)]

    def leaf_winograd(bld: HybridSSABuilder, X: list[int], Y: list[int]) -> list[int]:
        s1, s2, s3, s4 = emit_winograd_a_pre(bld, X[0], X[1], X[2], X[3])
        res = emit_winograd_block_with_a_pre(
            bld, X[0], X[1], X[3], s1, s2, s3, s4, Y[0], Y[1], Y[2], Y[3], acc=None
        )
        return [res[(0, 0)], res[(0, 1)], res[(1, 0)], res[(1, 1)]]

    for stage_outer_ab in (False, True):
        bld = HybridSSABuilder()
        # Extract 2x2 subblocks of A (0..15) and B (16..31)
        def get_blk(base: int, bi: int, bj: int) -> list[int]:
            vals = [
                base + (2 * bi + u) * 4 + (2 * bj + v)
                for u in range(2)
                for v in range(2)
            ]
            if stage_outer_ab and (bi, bj) == (0, 0):
                return [bld.copy(v) for v in vals]
            return vals

        A00, A01 = get_blk(0, 0, 0), get_blk(0, 0, 1)
        A10, A11 = get_blk(0, 1, 0), get_blk(0, 1, 1)
        B00, B01 = get_blk(16, 0, 0), get_blk(16, 0, 1)
        B10, B11 = get_blk(16, 1, 0), get_blk(16, 1, 1)

        S1 = mat_add(bld, A10, A11)
        S2 = mat_sub(bld, S1, A00)
        S3 = mat_sub(bld, A00, A10)
        S4 = mat_sub(bld, A01, S2)

        T1 = mat_sub(bld, B01, B00)
        T2 = mat_sub(bld, B11, T1)
        M5 = leaf_winograd(bld, S1, T1)
        M6 = leaf_winograd(bld, S2, T2)
        T4 = mat_sub(bld, B10, T2)

        M1 = leaf_winograd(bld, A00, B00)
        U2 = mat_add(bld, M1, M6)
        M2 = leaf_winograd(bld, A01, B10)
        C00 = mat_add(bld, M1, M2)

        U4 = mat_add(bld, U2, M5)
        M3 = leaf_winograd(bld, S4, B11)
        C01 = mat_add(bld, U4, M3)

        T3 = mat_sub(bld, B11, B01)
        M7 = leaf_winograd(bld, S3, T3)
        U3 = mat_add(bld, U2, M7)
        C11 = mat_add(bld, U4, M7)

        M4 = leaf_winograd(bld, A11, T4)
        C10 = mat_add(bld, U3, M4)

        outs = [
            C00[0], C00[1], C01[0], C01[1],
            C00[2], C00[3], C01[2], C01[3],
            C10[0], C10[1], C11[0], C11[1],
            C10[2], C10[3], C11[2], C11[3],
        ]
        prog = canonicalize_ssa(SSAProgram(bld.ops, tuple(outs)))
        cands.append((f"H5_49m_2level_stage{int(stage_outer_ab)}", prog))

    return cands


def evaluate_all_hybrid_families() -> dict[str, tuple[int, str, SSAProgram, str]]:
    """Build, exact-allocate, and verify all 5 hybrid families.
    Returns dict family_key -> (best_score, best_name, best_prog, best_ir).
    """
    best667_ir = (SWARM_DIR / "BEST" / "best_4x4.ir").read_text(encoding="utf-8")
    p667, _ = parse_ir_to_ssa(best667_ir)
    p667 = canonicalize_ssa(p667)

    families = [
        ("H1_63mul_1blk", generate_family_h1_63mul(p667)),
        ("H2_62mul_sharedAB", generate_family_h2_62mul(p667)),
        ("H3_60mul_4blk", generate_family_h3_60mul(p667)),
        ("H4_winograd68_quad", generate_family_h4_waksman_winograd68(p667)),
        ("H5_49mul_2level", generate_family_h5_49mul_2level()),
    ]

    summary: dict[str, tuple[int, str, SSAProgram, str]] = {}
    for fam_key, cands in families:
        best_sc = 10**9
        best_nm = ""
        best_prog: Optional[SSAProgram] = None
        best_ir = ""
        for idx, (nm, prog) in enumerate(cands):
            asg, sc, _ = solve_tier_exact(
                prog, cutoff=best_sc, max_tier=8, need_assignment=True, time_limit=0.4
            )
            if asg is not None and sc < best_sc:
                ir = emit_ir_from_ssa(prog, asg)
                v_sc = verify_and_score_ir(ir)
                assert v_sc == sc, f"Mismatch {v_sc} vs {sc} on {nm}"
                best_sc = v_sc
                best_nm = nm
                best_prog = prog
                best_ir = ir

        # Run quick Unison CP-SAT window rescheduling polish on each family's best candidate!
        if best_prog is not None:
            rp, rasg, rsc = cpsat_joint_window_polish(
                best_prog, band=16, max_tier=8, time_limit=2.5
            )
            if rp is not None and rasg is not None and rsc < best_sc:
                ir2 = emit_ir_from_ssa(rp, rasg)
                v_sc2 = verify_and_score_ir(ir2)
                if v_sc2 < best_sc:
                    best_sc = v_sc2
                    best_nm = best_nm + "+cpsat16"
                    best_prog = rp
                    best_ir = ir2

        assert best_prog is not None
        nmul = sum(1 for op in best_prog.ops if op.code == "mul")
        nadd = sum(1 for op in best_prog.ops if op.code == "add")
        nsub = sum(1 for op in best_prog.ops if op.code == "sub")
        ncpy = sum(1 for op in best_prog.ops if op.code == "copy")
        print(
            f"[Hybrid {fam_key:20s}] tested={len(cands):4d} | best={best_sc:4d} "
            f"(mul={nmul}, add={nadd}, sub={nsub}, copy={ncpy}, ops={len(best_prog.ops)}) | {best_nm}",
            flush=True,
        )
        summary[fam_key] = (best_sc, best_nm, best_prog, best_ir)

    return summary


if __name__ == "__main__":
    evaluate_all_hybrid_families()
