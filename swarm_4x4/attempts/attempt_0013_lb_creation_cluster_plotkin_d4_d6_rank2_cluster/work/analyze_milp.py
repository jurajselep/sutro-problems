"""Analyze exact CreationLog MILP bounds, minimal constraint sets, and potential +1/+2 sharpenings."""
from __future__ import annotations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def solve_creation_milp(include_bm_bh_cluster: bool = False, include_b_case: bool = True, drop_set: set[str] = set()):
    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)
    b_range = range(1, 9) if include_b_case else [0]
    for b_case in b_range:
        vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
            "k2_LH", "k2_LM", "base_cnt", "base_in_Rext", "m_in", "LowQ_0", "HighQ_0", "QNZ_1", "recs_tot"
        ]
        nV = len(vnames); idx = {nm: i for i, nm in enumerate(vnames)}
        rows, ubs = [], []
        def ge(d, rhs):
            r = np.zeros(nV)
            for k, v in d.items(): r[idx[k]] = -float(v)
            rows.append(r); ubs.append(-float(rhs))
        def le(d, rhs): ge({k: -v for k, v in d.items()}, -rhs)
        def eq(d, rhs): ge(d, rhs); le(d, rhs)

        # ImDim arithmetic on pairs:
        # L: <= 2; B: <= 4 (in B34); M: <= 6 (in M56); H: >= 7 (in H7_non U Out)
        eq({"M56_LL": 1}, 0)
        eq({"H7_non_LL": 1, "H7_non_LB": 1, "Out_LL": 1, "Out_LB": 1}, 0)
        eq({f"Out_{p}": 1 for p in pairs}, 16)
        b34_d = {f"B34_{p}": 1 for p in pairs}
        ge({"B34_LL": 1}, 1)
        if b_case > 0:
            if b_case < 8:
                eq(b34_d, b_case)
                if "bb_cap" not in drop_set:
                    le({"M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, b_case * (b_case - 1) // 2)
            else:
                ge(b34_d, 8)

        if "first_h5" not in drop_set:
            ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
        if "first_h7" not in drop_set:
            ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

        if "k2" not in drop_set:
            ge({"Out_LH": 1, "k2_LH": -1}, 0)
            d_h_m = {f"H7_non_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
            d_h_m["Out_LH"] = -1; d_h_m["k2_LH"] = 1; ge(d_h_m, 0)
            ge({"Out_LM": 1, "k2_LM": -1}, 0)
            d_m_m = {f"M56_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
            d_m_m["Out_LM"] = -1; d_m_m["k2_LM"] = 1; ge(d_m_m, 0)

        if "rext" not in drop_set:
            d_rext = {f"{c}_{p}": 1 for c in ["M56", "H7_non"] for p in pairs}
            d_rext["Out_LM"] = -1; d_rext["Out_LH"] = -1; d_rext["m_in"] = -1; d_rext["base_in_Rext"] = -1
            ge(d_rext, 0)
            ge({"base_cnt": 1, "base_in_Rext": -1}, 0)
            if include_bm_bh_cluster:
                ge({"base_in_Rext": 4, "k2_LH": -1, "Out_BM": -1, "Out_BH": -1}, 0)
                ge({"base_cnt": 4, "k2_LH": -1, "k2_LM": -1, "Out_BM": -1, "Out_BH": -1}, 0)
            else:
                ge({"base_in_Rext": 4, "k2_LH": -1}, 0)
                ge({"base_cnt": 4, "k2_LH": -1, "k2_LM": -1}, 0)
            d_bcap = {f"B34_{p}": 1 for p in pairs}; d_bcap["base_cnt"] = -1; d_bcap["base_in_Rext"] = 1; ge(d_bcap, 0)

        if "linind" not in drop_set:
            d_linind = {f"{c}_{p}": 1 for c in ["B34", "M56", "H7_non"] for p in pairs}; d_linind["m_in"] = 1
            ge(d_linind, 16)
            le({"m_in": 1, "Out_MM": -1, "Out_MH": -1, "Out_HH": -1}, 0)

        dm = {f"M56_{p}": 1 for p in pairs}; dm["Out_LM"] = -1; ge(dm, 0)
        dh = {f"H7_non_{p}": 1 for p in pairs}; dh["Out_LH"] = -1; ge(dh, 0)

        if "d4" not in drop_set:
            d4 = {f"B34_{p}": 4 for p in pairs}
            for c in ["M56", "H7_non", "Out"]:
                for p in ["LB", "LM", "LH"]: d4[f"{c}_{p}"] = d4.get(f"{c}_{p}", 0) + 2
            ge(d4, 60)
        if "d6" not in drop_set:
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
    return best


if __name__ == "__main__":
    print("Baseline check_rext_fixed:", solve_creation_milp(False, True, set()))
    print("With Out_BM+Out_BH in 4-cluster:", solve_creation_milp(True, True, set()))
    for item in ["bb_cap", "first_h5", "first_h7", "k2", "rext", "linind", "d4", "d6"]:
        print(f"Drop {item:10s}:", solve_creation_milp(True, True, {item}))
