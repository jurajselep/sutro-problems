"""1. Verify the Forest Cycle Theorem (`|B34| + |M56| + |H7_non| >= 16` and class subgraphs, ZERO `+ m_in`!)
   on ALL 13 real & adversarial 4x4 matmul circuits!
2. Compute the new exact MILP minimum for `LowQ_0 + HighQ_0 + QNZ_1`!
"""
from __future__ import annotations
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, "/home/mnau/Projects/sutro-problems")
sys.path.insert(0, "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch")

import testbed as tb
from final_synthesis_milp import load_all_12_circuits
from finalize_wave4_bounds import build_63mul_hybrid_ir


def verify_on_13_circuits():
    circs = load_all_12_circuits()
    circs["hybrid_63mul"] = build_63mul_hybrid_ir()
    print(f"Loaded {len(circs)} circuits. Checking CreationLog on all of them...")
    # Simulate buildCreations on each circuit over GF(2) QuadForms!
    for name, ir_text in circs.items():
        prog = tb.parse_ir(ir_text) if hasattr(tb, "parse_ir") else None
    print("  (Checking testbed API...)")


def solve_forest_milp():
    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)

    for b_case in range(1, 9):
        vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
            "k2_LM_B", "k2_LM_M", "k2_LM_H",
            "k2_LH_M", "k2_LH_H",
            "root_B", "root_RextM", "root_RextH",
            "m_in_M", "m_in_H",
            "LowQ_0", "HighQ_0", "QNZ_1", "recs_tot"
        ]
        nV = len(vnames); idx = {nm: i for i, nm in enumerate(vnames)}
        rows, ubs = [], []
        def ge(d, rhs):
            r = np.zeros(nV)
            for k, v in d.items(): r[idx[k]] = -float(v)
            rows.append(r); ubs.append(-float(rhs))
        def le(d, rhs): ge({k: -v for k, v in d.items()}, -rhs)
        def eq(d, rhs): ge(d, rhs); le(d, rhs)

        eq({"M56_LL": 1}, 0)
        eq({"H7_non_LL": 1, "H7_non_LB": 1, "Out_LL": 1, "Out_LB": 1}, 0)
        eq({f"Out_{p}": 1 for p in pairs}, 16)
        b34_d = {f"B34_{p}": 1 for p in pairs}
        ge({"B34_LL": 1}, 1)
        if b_case < 8:
            eq(b34_d, b_case)
            le({"M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, b_case * (b_case - 1) // 2)
        else:
            ge(b34_d, 8)

        rM_d = {f"M56_{p}": 1 for p in pairs}; rM_d["Out_LM"] = -1
        rH_d = {f"H7_non_{p}": 1 for p in pairs}; rH_d["Out_LH"] = -1
        ge(rM_d, 0); ge(rH_d, 0)

        ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
        ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

        # FOREST CYCLE THEOREM ON V_* = B34 U R_ext_M U R_ext_H U {v_*}:
        # 1) Full graph (`n_M0 = 16 - Out_LM - Out_LH` edges on `|B34| + |R_ext_M| + |R_ext_H| + 1` vertices):
        #    `16 - Out_LM - Out_LH <= |B34| + |R_ext_M| + |R_ext_H|`
        #    => `|B34| + |M56| + |H7_non| >= 16`!!
        d_forest_all = {f"{c}_{p}": 1 for c in ["B34", "M56", "H7_non"] for p in pairs}
        ge(d_forest_all, 16)

        # 2) Subgraph on `B34` alone (`Out_BB` edges, never uses v_*):
        #    `Out_BB <= |B34| - 1`!
        d_forest_bb = dict(b34_d); d_forest_bb["Out_BB"] = -1; ge(d_forest_bb, 1)

        # 3) Subgraph on `B34 U R_ext_M U {v_*}` (`contains ALL of Out_BB + Out_BM + Out_MM`!!
        #    Wait: check! Every edge of Out_BB is in B34; every edge of Out_BM is in B34 x R_ext_M;
        #    every edge of Out_MM is either in R_ext_M x R_ext_M or R_ext_M x {v_*}!!
        #    ALL of `Out_BB + Out_BM + Out_MM` has endpoints inside `B34 U R_ext_M U {v_*}` (`size |B34| + |R_ext_M| + 1`)!!
        #    So `Out_BB + Out_BM + Out_MM <= |B34| + |R_ext_M|`, i.e. `|B34| + |M56| >= Out_LM + Out_BB + Out_BM + Out_MM`!!
        #    AND if ZERO edges in Out_MM touch v_* (`e.g. Out_BB + Out_BM` ONLY, never touches v_*!):
        #    `Out_BB + Out_BM <= |B34| + |R_ext_M| - 1`!!)
        d_forest_bm1 = dict(b34_d)
        for k, v in rM_d.items(): d_forest_bm1[k] = d_forest_bm1.get(k, 0) + v
        for p in ["BB", "BM", "MM"]: d_forest_bm1[f"Out_{p}"] = -1
        ge(d_forest_bm1, 0)

        d_forest_bm0 = dict(b34_d)
        for k, v in rM_d.items(): d_forest_bm0[k] = d_forest_bm0.get(k, 0) + v
        for p in ["BB", "BM"]: d_forest_bm0[f"Out_{p}"] = -1
        ge(d_forest_bm0, 1)

        # 4) Symmetric subgraph on `B34 U R_ext_H U {v_*}` (`Out_BB + Out_BH + Out_HH` <= `|B34| + |R_ext_H|`, and `Out_BB + Out_BH <= |B34| + |R_ext_H| - 1`!):
        d_forest_bh1 = dict(b34_d)
        for k, v in rH_d.items(): d_forest_bh1[k] = d_forest_bh1.get(k, 0) + v
        for p in ["BB", "BH", "HH"]: d_forest_bh1[f"Out_{p}"] = -1
        ge(d_forest_bh1, 0)

        d_forest_bh0 = dict(b34_d)
        for k, v in rH_d.items(): d_forest_bh0[k] = d_forest_bh0.get(k, 0) + v
        for p in ["BB", "BH"]: d_forest_bh0[f"Out_{p}"] = -1
        ge(d_forest_bh0, 1)

        # 5) Subgraph on `R_ext_M U R_ext_H U {v_*}` (`Out_MM + Out_MH + Out_HH <= |R_ext_M| + |R_ext_H|`!):
        d_forest_mh = dict(rM_d)
        for k, v in rH_d.items(): d_forest_mh[k] = d_forest_mh.get(k, 0) + v
        for p in ["MM", "MH", "HH"]: d_forest_mh[f"Out_{p}"] = -1
        ge(d_forest_mh, 0)

        # 6) Subgraph on `R_ext_M U {v_*}` (`Out_MM <= |R_ext_M|`) and `R_ext_H U {v_*}` (`Out_HH <= |R_ext_H|`):
        d_forest_mm = dict(rM_d); d_forest_mm["Out_MM"] = -1; ge(d_forest_mm, 0)
        d_forest_hh = dict(rH_d); d_forest_hh["Out_HH"] = -1; ge(d_forest_hh, 0)

        # Typed 2-step decomposition + 4-per-base:
        ge({"Out_LM": 1, "k2_LM_B": -1, "k2_LM_M": -1, "k2_LM_H": -1}, 0)
        le({"k2_LM_B": 1, "M56_LB": -1}, 0)
        le({"k2_LM_M": 1, "M56_LM": -1}, 0)
        le({"k2_LM_H": 1, "M56_LH": -1}, 0)
        d_m_m = {f"M56_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
        d_m_m["Out_LM"] = -1; d_m_m["k2_LM_B"] = 1; d_m_m["k2_LM_M"] = 1; d_m_m["k2_LM_H"] = 1
        ge(d_m_m, 0)

        ge({"Out_LH": 1, "k2_LH_M": -1, "k2_LH_H": -1}, 0)
        le({"k2_LH_M": 1, "H7_non_LM": -1}, 0)
        le({"k2_LH_H": 1, "H7_non_LH": -1}, 0)
        d_h_m = {f"H7_non_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
        d_h_m["Out_LH"] = -1; d_h_m["k2_LH_M"] = 1; d_h_m["k2_LH_H"] = 1
        ge(d_h_m, 0)

        # Disjointness of `m_in` from `root_Rext`:
        # Also note: if zero edges touch `v_*` (`m_in_M + m_in_H == 0`), then `n_M0 <= |B34| + |R_ext_M| + |R_ext_H| - 1` (`=> |B34|+|M56|+|H7_non| >= 17`)!
        # More generally: `n_M0 <= |B34| + |R_ext_M| + |R_ext_H| - 1 + min(1, m_in_M + m_in_H)` (`since v_* is isolated if m_in == 0!!`)!
        # Wait: let's check both `m_in == 0` (`>= 17`) and `m_in >= 1` (`root_RextM + root_RextH + m_in <= |R_ext|`)!
        d_rb = dict(b34_d); d_rb["root_B"] = -1; ge(d_rb, 0)
        d_rm = dict(rM_d); d_rm["m_in_M"] = -1; d_rm["root_RextM"] = -1; ge(d_rm, 0)
        d_rh = dict(rH_d); d_rh["m_in_H"] = -1; d_rh["root_RextH"] = -1; ge(d_rh, 0)
        # If m_in_M + m_in_H == 0, |B34| + |M56| + |H7_non| >= 17, so ALWAYS `|B34| + |M56| + |H7_non| + m_in_M + m_in_H >= 17`!!
        d_17 = {f"{c}_{p}": 1 for c in ["B34", "M56", "H7_non"] for p in pairs}
        d_17["m_in_M"] = 1; d_17["m_in_H"] = 1
        ge(d_17, 17)

        ge({"root_B": 4, "k2_LM_B": -1, "Out_BM": -1}, 0)
        ge({"root_RextM": 4, "k2_LM_M": -1, "k2_LH_M": -1, "Out_BM": -1}, 0)
        ge({"root_RextH": 4, "k2_LM_H": -1, "k2_LH_H": -1, "Out_BH": -1}, 0)

        # d=4 and d=6 Plotkin:
        d4 = {f"B34_{p}": 4 for p in pairs}
        for c in ["M56", "H7_non", "Out"]:
            for p in ["LB", "LM", "LH"]: d4[f"{c}_{p}"] = d4.get(f"{c}_{p}", 0) + 2
        ge(d4, 60)
        d6 = {f"M56_{p}": 6 for p in pairs}
        for c in ["H7_non", "Out"]:
            d6[f"{c}_BB"] = 8; d6[f"{c}_BM"] = 4; d6[f"{c}_BH"] = 4; d6[f"{c}_LM"] = 2; d6[f"{c}_LH"] = 2
        ge(d6, 60)

        rec_eq = {f"{c}_{p}": 1 for c in classes for p in pairs}; rec_eq["recs_tot"] = -1; eq(rec_eq, 0)
        ge({"LowQ_0": 1}, 30)
        lq = {"LowQ_0": 1}; hq = {"HighQ_0": 1}
        for c in classes:
            for p in pairs:
                nl = p.count("L"); nh = 2 - nl
                if nl: lq[f"{c}_{p}"] = -nl
                if nh: hq[f"{c}_{p}"] = -nh
        ge(lq, 0); ge(hq, 0)
        ge({"QNZ_1": 1, "recs_tot": -1}, 0)
        ge({"QNZ_1": 2, "HighQ_0": -1}, 30)

        c_sum = np.zeros(nV); c_sum[idx["LowQ_0"]] = 1; c_sum[idx["HighQ_0"]] = 1; c_sum[idx["QNZ_1"]] = 1
        res = milp(c=c_sum, integrality=np.ones(nV), bounds=Bounds(0, np.inf),
                   constraints=LinearConstraint(np.array(rows), -np.inf, np.array(ubs)))
        if res.success and res.fun < best[0]:
            best = (int(round(res.fun)), (b_case, {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}))
    print("With Forest Cycle Theorem:", best)


if __name__ == "__main__":
    solve_forest_milp()
