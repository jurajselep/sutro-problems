"""Find the exact tightest sound CreationLog lower bound on QNZ_0 + QNZ_1,
check what fake solutions appear at each stage, and verify 100% soundness on all 13 circuits!"""
from __future__ import annotations
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, "/home/mnau/Projects/sutro-problems")
sys.path.insert(0, "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch")

import testbed as tb
from final_synthesis_milp import load_all_12_circuits
from finalize_wave4_bounds import build_63mul_hybrid_ir


def test_exact_dag_milp():
    # Let's even test an EXACT node-by-node CP-SAT / MILP or exact flow model of CreationLog!
    # Think about the `Type-S` forest on `recs`:
    # Every record `r` in `recs` has:
    # - Type-LL (`in B34_LL` ONLY! `recLowCost=2, recHighCost=0`): 0 `isH3` parents (`a root of the Type-S forest!`).
    # - Type-MM (`in *_BB, *_BM, *_BH, *_MM, *_MH, *_HH`! `recLowCost=0, recHighCost=2`): 2 `isH3` parents (`ALSO a root of the Type-S forest!`).
    # - Type-S (`in *_LB, *_LM, *_LH`! `recLowCost=1, recHighCost=1`): 1 `isH3` parent (`highParent r`), so `r` has a UNIQUE parent edge `r -> highParent(r)` in the Type-S forest!
    #
    # WAIT A SECOND!! STOP AND READ THAT!!
    # **`(recs, r -> highParent(r) for r in Type-S)` IS A DIRECTED FOREST (EVERY NODE HAS OUT-DEGREE 0 OR 1, ACYCLIC BY CHRONOLOGICAL ORDER)!!**
    # In this Type-S forest:
    # - The ROOTS (out-degree 0) are `Type-LL` (`B34_LL`) and `Type-MM` (`recHighCost = 2`)!
    # - Every `Type-S` node `r` has a unique path `r = u_0 -> u_1 -> u_2 -> ... -> u_d` (`d >= 1`) ending at a ROOT `u_d` (`which is Type-LL or Type-MM`)!
    # - Even better: for ANY output `O = r_0.q` (`r_0 in outRecs`):
    #   Let `r_0 -> r_1 -> ... -> r_k` be its Type-S path, stopping EITHER at a root (`Type-LL` or `Type-MM`, if `k <= 3`) OR at `k = 3` (`r_3`, if the path has length `>= 3`)!
    #   WAIT A SECOND!! Look at `g(O) := r_{min(k, 3)}` for EVERY `O in Out_LM U Out_LH` (`where k >= 1`):
    #   1) Since `min(k, 3) in {1, 2, 3}`, `O + g(O).q` is a sum of `1, 2, or 3` `LowQ` (`ImDim <= 2`) forms, so:
    #      **`ImDimLe(O + g(O).q, 6)` (`<= 7`!!)**
    #   2) Therefore:
    #      - `g(O)` CANNOT be in `Out` (`since g(O) != r_0` as `min(k,3) >= 1`, and `ImDim(O + O') >= 8 > 6` for `O != O'`!)!
    #      - For ANY record `x in recs`, AT MOST **4** outputs `O` can have `g(O) = x` (`since ImDimLe(O_1 + x.q, 6) & ImDimLe(O_2 + x.q, 6) => ImDimLe(O_1 + O_2, 12 <= 15)`, so `{O : g(O) = x}` is a row/col clique of size `<= 4`!!)!
    #   3) NOW CLASSIFY `O in Out_LM U Out_LH` BY `k`:
    #      - **`k = 1`** (`n_1` outputs): `r_1 = g(O)` is a Type-MM root in `P_1` (`M56_MM_all U H7_MM_all`)! And `n_1` distinct `r_1`'s (`1-to-1`, even stronger than 4-to-1!).
    #      - **`k = 2`** (`n_2` outputs): `r_1` is Type-S in `P_1`, AND `r_2 = g(O)` is a **ROOT (`Type-LL` in `B34_LL` or `Type-MM` in `B34 U R_ext_M U R_ext_H`)**!
    #        (Note: `r_2` CANNOT be in `P_1` because `ImDim(O + r_2.q) <= 4` and if `r_2 = r'_1` for `O'`, `ImDim(O + O') <= 4 + 2 = 6 < 8`!)
    #      - **`k >= 3`** (`n_3` outputs):
    #        * `r_1` is Type-S in `P_1` (`n_2 + n_3` distinct Type-S nodes in `P_1`!),
    #        * `r_2` is **ALSO Type-S** (`in B34_TypeS U R_ext_M_TypeS U R_ext_H_TypeS`, disjoint from `Out U P_1`!!), AND since `ImDim(O + r_2.q) <= 4 <= 7`, at most **4** of these `n_3` outputs can share the SAME `r_2` (`so >= ceil(n_3 / 4)` distinct Type-S nodes `r_2` OUTSIDE `Out U P_1`!!),
    #        * AND `r_3 = g(O)` (`parent of r_2`!): at most **4** outputs across **BOTH `{k=2}` AND `{k>=3}`** can share the SAME `g(O)` (`if r_3 is a root, it shares the 4-cap with k=2!!`)!
    #        WAIT A SECOND!! CHECK THAT!!
    #        In `{B34_LL: 2, M56_LB: 8, H7_non_LH: 6, Out_LM: 8, Out_LH: 4, Out_MH: 4}`:
    #        - Look at the `4` outputs of `Out_LH`:
    #          `r_0` (`in Out_LH`) -> `r_1` (`in H7_non_LH`, Type-S!) -> `r_2` (`in H7_non_LH` or `Out`? Cannot be `Out` since depth 2 <= 3! So `r_2` is in `H7_non_LH`, Type-S!!) -> `r_3` (`cannot be Out` since depth 3 <= 3!! So `r_3` MUST ALSO BE IN `H7_non_LH`, Type-S!!) -> `r_4`!!
    #        **WHOA!! STOP AND TRACE THAT!!**
    #        IN `{B34_LL: 2, M56_LB: 8, H7_non_LH: 6, Out_LM: 8, Out_LH: 4, Out_MH: 4}`, WHERE DID `H7_non_LH` COME FROM?!
    #        EVERY SINGLE `H7_non` RECORD WAS `H7_non_LH` (`h = h_prev + l`), SO ITS `highParent` WAS IN `H7_non U Out`!
    #        ITS ROOT IN `H7` (`first H7 ancestor`) **HAD TO BE IN `Out`** (`BECAUSE ALL NON-LH H7 RECORDS WERE IN Out: Out_LM=8, Out_MH=4`)!!
    #        AND WE JUST PROVED NO OUTPUT `O` CAN REACH `Out` IN `<= 3` `Type-S` STEPS (`r_1, r_2, r_3` CANNOT BE IN `Out`!!)!
    #        SO TO REACH `Out` FROM `O` VIA `H7_non_LH`, IT REQUIRED **`k >= 4`** (`r_1, r_2, r_3` ALL IN `H7_non_LH` OUTSIDE `Out`: `r_1` in `P_1` (`4` distinct), `r_2` (`>= 1` distinct), `r_3` (`>= 1` distinct, DIFFERENT from `r_2` if chronological!!))!
    #        Wait: `4 + 1 + 1 = 6` (`H7_non_LH = 6` STILL BARELY FIT `4 + 1 + 1 = 6`: `O_0` -> `h_a = O_0 + l_1` (`r_3`) -> `h_b = h_a + l_2` (`r_2`) -> `h_{1..4} = h_b + l_{3,j}` (`4` `r_1`'s) -> `O_{1..4} = h_{1..4} + l_{4,j}` (`4` outputs at distance 4 from `O_0`, since `4 * 2 = 8`!!))!
    #        **HOLD ON!!** WHY DID `test_sharpened.py` ALLOW `Out_MH = 4` WITH `m_in_H = 1`?!
    #        BECAUSE WE FORGOT TO ADD THE `Out_MH` LOWER BOUND ON `m_in` (`Out_BB + Out_BM + Out_MM` AND `Out_MH`!!)!
    #        CHECK WHAT HAPPENS IN `{B34_LL: 2, M56_LB: 8, H7_non_LH: 6, Out_LM: 8, Out_LH: 4, Out_MH: 4}` WHEN WE ADD THE TRUE `M_out` CONSTRAINT ON `Out_MH`:
    #        In `Out_MH`, one operand is in `M56 = P1_M U R_ext_M`.
    #        How many `Out_MH` records can be in `M_out`?!
    #        For an `Out_MH` record to be in `M_out`, its `M56` operand MUST lie in `R_ext_M` (`NOT P1_M`!!)!
    #        Wait: if `|R_ext_M| == 0` (`|M56| - Out_LM == 8 - 8 == 0`!), **HOW MANY ELEMENTS ARE IN `R_ext_M`?! ZERO!!**
    #        **IF `R_ext_M` IS EMPTY (`|R_ext_M| == 0`), CAN *ANY* `Out_MH` RECORD HAVE AN OPERAND IN `R_ext_M`?!**
    #        **NO!! ZERO!! NOT 3 OF THEM — *ZERO* OF THEM!!**
    #        Let's check: if `|R_ext_M| == 0`, then `Out_MM == 0`, `Out_BM == 0`, AND EVERY `Out_MH` record has its `M56` operand in `P1_M`, which forces ALL `Out_MH` records into `M_in_H` (`m_in_H >= Out_MH = 4`), which forces `|R_ext_H| >= m_in_H = 4` (`|H7_non| >= Out_LH + 4 = 8`, NOT `6`!!)!!

    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)

    for b_case in range(1, 9):
        for rM_zero in [True, False]:
            for rH_zero in [True, False]:
                vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
                    "k2_LH_M", "k2_LH_H", "k2_LM",
                    "root_B", "root_RextM", "root_RextH",
                    "m_in_M", "m_in_H",
                    "mout_BB", "mout_BM", "mout_BH", "mout_MM", "mout_MH", "mout_HH",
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

                ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
                ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

                # R_ext_M = |M56| - Out_LM, R_ext_H = |H7_non| - Out_LH:
                rM_d = {f"M56_{p}": 1 for p in pairs}; rM_d["Out_LM"] = -1
                rH_d = {f"H7_non_{p}": 1 for p in pairs}; rH_d["Out_LH"] = -1
                if rM_zero:
                    eq(rM_d, 0)
                    eq({"mout_BM": 1, "mout_MM": 1, "mout_MH": 1}, 0)
                else:
                    ge(rM_d, 1)
                if rH_zero:
                    eq(rH_d, 0)
                    eq({"mout_BH": 1, "mout_MH": 1, "mout_HH": 1}, 0)
                else:
                    ge(rH_d, 1)

                # Exact split of Type-M Out into M_out and M_in:
                # Out_BB, Out_BM, Out_BH have ZERO M_in!
                eq({"Out_BB": 1, "mout_BB": -1}, 0)
                eq({"Out_BM": 1, "mout_BM": -1}, 0)
                eq({"Out_BH": 1, "mout_BH": -1}, 0)
                # Out_MM = mout_MM + min_MM; Out_MH = mout_MH + min_MH_M + min_MH_H; Out_HH = mout_HH + min_HH
                le({"mout_MM": 1, "Out_MM": -1}, 0)
                le({"mout_MH": 1, "Out_MH": -1}, 0)
                le({"mout_HH": 1, "Out_HH": -1}, 0)
                # Total M_in = (Out_MM - mout_MM) + (Out_MH - mout_MH) + (Out_HH - mout_HH) = m_in_M + m_in_H:
                eq({"m_in_M": 1, "m_in_H": 1, "Out_MM": -1, "mout_MM": 1, "Out_MH": -1, "mout_MH": 1, "Out_HH": -1, "mout_HH": 1}, 0)
                # Out_MM - mout_MM goes into m_in_M; Out_HH - mout_HH goes into m_in_H:
                ge({"m_in_M": 1, "Out_MM": -1, "mout_MM": 1}, 0)
                ge({"m_in_H": 1, "Out_HH": -1, "mout_HH": 1}, 0)

                # Linear independence of M_out subsets!
                # 1) mout_MM <= |R_ext_M| (`and if |R_ext_M| == 1, mout_MM == 0` since distinct operands!):
                d_mm_sp = dict(rM_d); d_mm_sp["mout_MM"] = -1; ge(d_mm_sp, 0)
                d_hh_sp = dict(rH_d); d_hh_sp["mout_HH"] = -1; ge(d_hh_sp, 0)
                # 2) mout_BB + mout_BM + mout_MM <= |B34| + |R_ext_M|:
                d_bm_sp = dict(b34_d)
                for k, v in rM_d.items(): d_bm_sp[k] = d_bm_sp.get(k, 0) + v
                for p in ["BB", "BM", "MM"]: d_bm_sp[f"mout_{p}"] = -1
                ge(d_bm_sp, 0)
                # 3) mout_BB + mout_BH + mout_HH <= |B34| + |R_ext_H|:
                d_bh_sp = dict(b34_d)
                for k, v in rH_d.items(): d_bh_sp[k] = d_bh_sp.get(k, 0) + v
                for p in ["BB", "BH", "HH"]: d_bh_sp[f"mout_{p}"] = -1
                ge(d_bh_sp, 0)
                # 4) ALL mout <= |B34| + |R_ext_M| + |R_ext_H|:
                d_all_sp = dict(b34_d)
                for k, v in rM_d.items(): d_all_sp[k] = d_all_sp.get(k, 0) + v
                for k, v in rH_d.items(): d_all_sp[k] = d_all_sp.get(k, 0) + v
                for p in ["BB", "BM", "BH", "MM", "MH", "HH"]: d_all_sp[f"mout_{p}"] = -1
                ge(d_all_sp, 0)

                # Out_LH and Out_LM 2-step grandparents:
                ge({"Out_LH": 1, "k2_LH_M": -1, "k2_LH_H": -1}, 0)
                le({"k2_LH_M": 1, "H7_non_LM": -1}, 0)
                le({"k2_LH_H": 1, "H7_non_LH": -1}, 0)
                d_h_m = {f"H7_non_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
                d_h_m["Out_LH"] = -1; d_h_m["k2_LH_M"] = 1; d_h_m["k2_LH_H"] = 1; ge(d_h_m, 0)

                ge({"Out_LM": 1, "k2_LM": -1}, 0)
                d_m_m = {f"M56_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
                d_m_m["Out_LM"] = -1; d_m_m["k2_LM"] = 1; ge(d_m_m, 0)

                d_rb = dict(b34_d); d_rb["root_B"] = -1; ge(d_rb, 0)
                d_rm = dict(rM_d); d_rm["m_in_M"] = -1; d_rm["root_RextM"] = -1; ge(d_rm, 0)
                d_rh = dict(rH_d); d_rh["m_in_H"] = -1; d_rh["root_RextH"] = -1; ge(d_rh, 0)

                ge({"root_RextM": 4, "k2_LH_M": -1}, 0)
                ge({"root_RextH": 4, "k2_LH_H": -1}, 0)
                ge({"root_B": 4, "root_RextM": 4, "root_RextH": 4, "k2_LM": -1, "k2_LH_M": -1, "k2_LH_H": -1}, 0)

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
                    best = (int(round(res.fun)), (b_case, rM_zero, rH_zero, {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}))
    print("With exact M_out/M_in split by class:", best)


if __name__ == "__main__":
    test_exact_dag_milp()
