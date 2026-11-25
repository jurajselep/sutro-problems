"""Step 3a, 3c, 3d: Score all existing 4x4 solutions, dissect best_667.ir,
and measure stage bounds (Gap Table) for both UB and LB."""
from __future__ import annotations

import glob
import math
import os
import sys
from collections import Counter

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, ROOT)

import matmul  # noqa: E402
from matmul import matmul as mm  # noqa: E402
from matmul.submissions.hkkk_ilp_4x4 import solve_assignment  # noqa: E402


def addr_cost(a: int) -> int:
    return math.isqrt(a - 1) + 1


def extract_ssa(ir: str):
    inputs, ops, outputs = mm._parse(ir)
    in_names = (
        [f"A_{i}_{k}" for i in range(4) for k in range(4)]
        + [f"B_{k}_{j}" for k in range(4) for j in range(4)]
    )
    cur = {a: in_names[idx] for idx, a in enumerate(inputs)}
    ssa_ops = []
    sym_in, _ = mm._symbolic_matmul(4)
    mem_poly = {a: p for a, p in zip(inputs, sym_in)}

    val_poly = {in_names[idx]: sym_in[idx] for idx in range(32)}

    temp_cnt = 0
    for t, (opc, oprs) in enumerate(ops):
        if opc == "copy":
            dst, s1 = oprs
            srcs = [s1]
            p_out = mem_poly[s1]
        else:
            if len(oprs) == 3:
                dst, s1, s2 = oprs
            else:
                dst, s2 = oprs
                s1 = dst
            srcs = [s1, s2]
            p_out = mm._POLYNOMIAL_BINARY[opc](mem_poly[s1], mem_poly[s2])
        in_vals = [cur[s] for s in srcs]
        temp_cnt += 1
        vname = f"v_{t}"
        ssa_ops.append((opc, vname, in_vals, dst, srcs, p_out))
        cur[dst] = vname
        mem_poly[dst] = p_out
        val_poly[vname] = p_out

    # Rename the 16 final values at output addresses to O_i_j
    final_map = {}
    for idx, a in enumerate(outputs):
        i, j = divmod(idx, 4)
        final_map[cur[a]] = f"O_{i}_{j}"

    clean_ssa = []
    for opc, vname, in_vals, dst, srcs, p_out in ssa_ops:
        nv = final_map.get(vname, vname)
        nis = [final_map.get(u, u) for u in in_vals]
        clean_ssa.append((opc, nv, nis))
    return inputs, ops, outputs, ssa_ops, clean_ssa


def main():
    irs = sorted(
        set(
            glob.glob(os.path.join(ROOT, "matmul/submissions/*4x4*.ir"))
            + glob.glob(os.path.join(ROOT, "matmul/submissions/best_6??.ir"))
            + glob.glob(os.path.join(ROOT, "matmul/*858*.ir"))
            + glob.glob(os.path.join(ROOT, "matmul_4x4/records/*.ir"))
        )
    )
    print("=== STEP 3a: EXISTING 4x4 SOLUTIONS SIDE-BY-SIDE ===")
    records = []
    for p in irs:
        txt = open(p).read()
        try:
            sc = matmul.score_4x4(txt)
            ins, ops, outs = mm._parse(txt)
            cnt = Counter(op for op, _ in ops)
            rel = os.path.relpath(p, ROOT)
            records.append((sc, rel, len(ops), cnt))
        except Exception as e:
            print(f"FAIL  | {p}: {e}")
    records.sort()
    for sc, rel, nops, cnt in records:
        print(
            f"  {sc:5d} | ops={nops:3d} "
            f"(mul={cnt['mul']:2d}, add={cnt['add']:2d}, sub={cnt['sub']:2d}, copy={cnt['copy']:2d}) | {rel}"
        )

    best_path = os.path.join(ROOT, "matmul/submissions/best_667.ir")
    txt = open(best_path).read()
    inputs, ops, outputs, ssa_ops, clean_ssa = extract_ssa(txt)

    print("\n=== STEP 3c: DEEP ANATOMY OF best_667.ir ===")
    all_reads = []
    op_costs = Counter()
    for opc, vname, in_vals, dst, srcs, p_out in ssa_ops:
        all_reads.extend(srcs)
        op_costs[opc] += sum(addr_cost(s) for s in srcs)
    all_reads.extend(outputs)
    op_costs["exit"] = sum(addr_cost(a) for a in outputs)

    max_addr = max(inputs + [x for _, o in ops for x in o] + outputs)
    print(f"Total ops: {len(ops)}, Total read events: {len(all_reads)}, Max addr: {max_addr}")
    print("Cost by stage:", dict(op_costs), "Total:", sum(op_costs.values()))
    print("\nAbel Tier Decomposition (cost = sum_{t>=0} R_{>t^2}):")
    r_tiers = []
    for t in range(8):
        r_above = sum(1 for a in all_reads if a > t * t)
        r_tiers.append(r_above)
        print(f"  t={t} (R_>{t*t:<2d}, outside addrs 1..{t*t:<2d}): {r_above:4d}")
    print(f"  Sum of R_>{{t^2}} = {sum(r_tiers)}")

    tier_hist = Counter(addr_cost(a) for a in all_reads)
    print("\nReads per Cost Tier:")
    for tier, c in sorted(tier_hist.items()):
        lo, hi = (tier - 1) ** 2 + 1, tier**2
        print(f"  Tier {tier} (addrs {lo:2d}..{hi:2d}, cap {2*tier-1:2d}): {c:3d} reads -> cost {c*tier:3d}")

    # Check live values per step!
    # Compute liveness of clean_ssa
    birth = {}
    last_read = {}
    for t, (opc, out, ins) in enumerate(clean_ssa):
        for v in ins:
            last_read[v] = t
        birth[out] = t
    T = len(clean_ssa)
    for i in range(4):
        for j in range(4):
            last_read[f"O_{i}_{j}"] = T
    for v in list(last_read):
        if v.startswith(("A_", "B_")):
            birth[v] = -1
    live_counts = []
    for g in range(T + 1):
        lv = sum(1 for v in birth if birth[v] < g <= last_read.get(v, birth[v] + 1))
        live_counts.append(lv)
    print(
        f"\nLive SSA values across gaps 0..{T}: "
        f"min={min(live_counts)}, max={max(live_counts)}, "
        f"start={live_counts[0]}, mid={live_counts[T//2]}, end={live_counts[-1]}"
    )

    # Check if best_667.ir's fixed SSA trace has ANY better address coloring via exact MILP!
    print("\n=== STEP 3d: MEASURING EXACT BOUNDS / SLACK ON best_667.ir ===")
    assign, exact_obj = solve_assignment(clean_ssa, max_addr=49, time_limit=60.0, verbose=True)
    print(f"Exact MILP minimum cost for best_667's fixed SSA trace: {exact_obj:.1f} (actual: 667)")

    # Inspect reduction tree shapes of the 16 outputs in best_667.ir
    # Map each polynomial to how it was formed
    tree_shapes = Counter()
    val_depth = {}
    for opc, vname, in_vals, dst, srcs, p_out in ssa_ops:
        if opc == "mul":
            val_depth[vname] = 0
        elif opc == "copy":
            val_depth[vname] = val_depth.get(in_vals[0], 0)
        elif opc in ("add", "sub"):
            d1, d2 = sorted([val_depth[in_vals[0]], val_depth[in_vals[1]]])
            val_depth[vname] = max(d1, d2) + 1
            if len(p_out) == 4:
                shape = "balanced (2+2)" if (d1 == 1 and d2 == 1) else f"chain ({d1}+{d2})"
                tree_shapes[shape] += 1
    print("Output reduction tree shapes in best_667.ir:", dict(tree_shapes))

    # Inspect copy targets & sources in best_667.ir
    print("\nAll 20 copy instructions in best_667.ir:")
    for t, (opc, vname, in_vals, dst, srcs, p_out) in enumerate(ssa_ops):
        if opc == "copy":
            monoms = list(p_out.keys())
            kind = "input" if len(monoms) == 1 and len(monoms[0]) == 1 else f"poly(terms={len(monoms)})"
            # identify input name
            v0 = monoms[0][0]
            nm = f"A[{v0//4},{v0%4}]" if v0 < 16 else f"B[{(v0-16)//4},{(v0-16)%4}]"
            print(
                f"  op {t:3d}: copy {dst:2d} (tier {addr_cost(dst)}) <- {srcs[0]:2d} (tier {addr_cost(srcs[0])}) "
                f"| {kind} {nm if kind=='input' else ''}"
            )


if __name__ == "__main__":
    main()
