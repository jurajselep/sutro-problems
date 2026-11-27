"""Test Forest Cycle Theorem WITH the exact Out_MH (`h != Out`, so `m_in_MH_M <= 4 * Out_LH`!) fix!"""
from __future__ import annotations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def solve_fixed_forest_milp():
    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)

    for b_case in range(1, 9):
        for rM_pos in [False, True]:
            for rH_pos in [False, True]:
                vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
                    "k2_LM_B", "k2_LM_M", "k2_LM_H",
                    "k2_LH_M", "k2_LH_H",
                    "c1_M", "c1_H",
                    "root_B", "root_RfarM", "root_RfarH",
                    "min_MM", "min_MH_M", "min_MH_H", "min_HH",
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

                le({"c1_M": 1, "M56_LH": -1}, 0)
                le({"c1_H": 1, "H7_non_LH": -1}, 0)
                # Notice: for M56_LH (`q = h + l`), can `h` be in `Out`?
                # Wait: if `q in M56` (`ImDim <= 6`) and `q = O_a + l` (`ImDim(l) <= 2`), YES (`ImDim 8 - 2 = 6`) -> that's `c1_M`!
                # If ALL `H7_non` records are 0 (`|H7_non| == 0`), then EVERY `M56_LH` record MUST get its `H` parent from `Out`, so **`M56_LH == c1_M`**!!
                # More generally: if `|H7_non| == 0`, `M56_LH == c1_M`; if `|H7_non| >= 1` and all non-LH H7_non == 0, `c1_H >= 1`!
                rM_d = {f"M56_{p}": 1 for p in pairs}; rM_d["Out_LM"] = -1; rM_d["c1_M"] = -1
                rH_d = {f"H7_non_{p}": 1 for p in pairs}; rH_d["Out_LH"] = -1; rH_d["c1_H"] = -1

                if not rM_pos:
                    eq(rM_d, 0)
                    eq({"mout_BM": 1, "mout_MM": 1, "mout_MH": 1, "min_MM": 1, "min_MH_M": 1, "root_RfarM": 1}, 0)
                else:
                    ge(rM_d, 1)

                if not rH_pos:
                    eq(rH_d, 0)
                    eq({"mout_BH": 1, "mout_MH": 1, "mout_HH": 1, "min_MH_H": 1, "min_HH": 1, "root_RfarH": 1}, 0)
                    # Also if Out_LH == 0 and c1_H == 0 and rH == 0 (`|H7_non| == 0`), M56_LH == c1_M!
                else:
                    ge(rH_d, 1)
                    d_fh7 = {f"H7_non_{p}": 1 for p in ["LM", "BB", "BM", "BH", "MM", "MH", "HH"]}
                    d_fh7["c1_H"] = 1; ge(d_fh7, 1)

                ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
                ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

                # Exact Type-MM Out split:
                eq({"Out_BB": 1, "mout_BB": -1}, 0)
                eq({"Out_BM": 1, "mout_BM": -1}, 0)
                eq({"Out_BH": 1, "mout_BH": -1}, 0)
                eq({"Out_MM": 1, "mout_MM": -1, "min_MM": -1}, 0)
                eq({"Out_MH": 1, "mout_MH": -1, "min_MH_M": -1, "min_MH_H": -1}, 0)
                eq({"Out_HH": 1, "mout_HH": -1, "min_HH": -1}, 0)

                # KEY FACT ON `min_MH_M`: `O_c = m + h` with `m in R_far_M` and `h in P1_H U Out U C1_H`:
                # Can `h` be in `Out`? NO (`ImDim(O_c + h) = ImDim(m) <= 6 <= 7`, impossible!)!
                # So `h` MUST lie in `P1_H U C1_H`, AND for fixed `h`, `(h + m_1) + (h + m_2) = m_1 + m_2` has `ImDim <= 12 <= 15`, so `<= 4` per `h`!
                ge({"Out_LH": 4, "c1_H": 4, "min_MH_M": -1}, 0)
                # Similarly for `M56_LH` not in `c1_M`: its `H` parent CANNOT be in `Out`, so it MUST be in `H7_non`:
                # if `|H7_non| == 0`, `M56_LH - c1_M == 0` -> `4*(|H7_non|) >= ...` or simply `M56_LH - c1_M <= 16 * |H7_non|`:
                d_mlh = {f"H7_non_{p}": 16 for p in pairs}; d_mlh["M56_LH"] = -1; d_mlh["c1_M"] = 1; ge(d_mlh, 0)

                # Forest Cycle Theorem on V_* = B34 U R_far_M U R_far_H U {v_*}:
                # Note: `min_MM` (`m1 in P1_M U C1_M`, error <= 2) + `min_MH_H` (`m in P1_M U C1_M`, error <= 2) + `min_HH` (`h1 in P1_H U Out U C1_H`, error <= 2)
                # ALL have error ImDim <= 2 (`so a simple cycle through v_* using <= 2 of THESE edges has error <= 4 <= 7`!!)!
                # CAREFUL: what about `min_MH_M` (`h in P1_H U C1_H`, error <= 2, `m in R_far_M`)? Its error `h + O_a` ALSO has `ImDim <= 2`!!
                # SO **ALL FOUR** (`min_MM, min_MH_M, min_MH_H, min_HH`) HAVE ERROR `ImDim <= 2` RELATIVE TO `v_*`!!
                # 1) Full forest on `B34 U R_far_M U R_far_H U {v_*}`:
                #    `16 - Out_LM - Out_LH <= |B34| + |R_far_M| + |R_far_H|` => `|B34| + |M56| + |H7_non| - c1_M - c1_H >= 16`!!
                d_fall = {f"{c}_{p}": 1 for c in ["B34", "M56", "H7_non"] for p in pairs}
                d_fall["c1_M"] = -1; d_fall["c1_H"] = -1
                ge(d_fall, 16)
                # And with Even-Subspace when `m_in == 0`: `|B34| + |M56| + |H7_non| - c1_M - c1_H + m_in >= 17`!
                d_f17 = dict(d_fall)
                for nm in ["min_MM", "min_MH_M", "min_MH_H", "min_HH"]: d_f17[nm] = 1
                ge(d_f17, 17)

                # 2) Subgraph on `B34 U R_far_M U {v_*}` (`contains Out_BB + Out_BM + Out_MM + min_MH_M`!):
                d_fbm = dict(b34_d)
                for k, v in rM_d.items(): d_fbm[k] = d_fbm.get(k, 0) + v
                for p in ["BB", "BM", "MM"]: d_fbm[f"Out_{p}"] = -1
                d_fbm["min_MH_M"] = -1
                ge(d_fbm, 0)

                # 3) Subgraph on `B34 U R_far_H U {v_*}` (`contains Out_BB + Out_BH + Out_HH + min_MH_H`!):
                d_fbh = dict(b34_d)
                for k, v in rH_d.items(): d_fbh[k] = d_fbh.get(k, 0) + v
                for p in ["BB", "BH", "HH"]: d_fbh[f"Out_{p}"] = -1
                d_fbh["min_MH_H"] = -1
                ge(d_fbh, 0)

                # 4) Subgraph on `B34` (`Out_BB <= |B34| - 1`):
                d_fbb = dict(b34_d); d_fbb["Out_BB"] = -1; ge(d_fbb, 1)

                # Typed 2-step + 4-per-base:
                ge({"Out_LM": 1, "k2_LM_B": -1, "k2_LM_M": -1, "k2_LM_H": -1}, 0)
                le({"k2_LM_B": 1, "M56_LB": -1}, 0)
                le({"k2_LM_M": 1, "M56_LM": -1}, 0)
                le({"k2_LM_H": 1, "M56_LH": -1, "c1_M": 1}, 0)
                d_m_m = {f"M56_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
                d_m_m["Out_LM"] = -1; d_m_m["k2_LM_B"] = 1; d_m_m["k2_LM_M"] = 1; d_m_m["k2_LM_H"] = 1
                ge(d_m_m, 0)

                ge({"Out_LH": 1, "k2_LH_M": -1, "k2_LH_H": -1}, 0)
                le({"k2_LH_M": 1, "H7_non_LM": -1}, 0)
                le({"k2_LH_H": 1, "H7_non_LH": -1, "c1_H": 1}, 0)
                d_h_m = {f"H7_non_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
                d_h_m["Out_LH"] = -1; d_h_m["k2_LH_M"] = 1; d_h_m["k2_LH_H"] = 1
                ge(d_h_m, 0)

                d_rb = dict(b34_d); d_rb["root_B"] = -1; ge(d_rb, 0)
                d_rm = dict(rM_d); d_rm["min_MM"] = -1; d_rm["min_MH_M"] = -1; d_rm["root_RfarM"] = -1; ge(d_rm, 0)
                d_rh = dict(rH_d); d_rh["min_MH_H"] = -1; d_rh["min_HH"] = -1; d_rh["root_RfarH"] = -1; ge(d_rh, 0)

                ge({"root_B": 4, "k2_LM_B": -1, "Out_BM": -1}, 0)
                ge({"root_RfarM": 4, "k2_LM_M": -1, "k2_LH_M": -1, "Out_BM": -1}, 0)
                ge({"root_RfarH": 4, "k2_LM_H": -1, "k2_LH_H": -1, "Out_BH": -1}, 0)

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
                    best = (int(round(res.fun)), (b_case, rM_pos, rH_pos, {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}))
    print("Fixed Forest MILP:", best)


if __name__ == "__main__":
    solve_fixed_forest_milp()
