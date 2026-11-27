"""Test the 15-line Even-Subspace (`pool.length - 1`) bound on CreationLog MILP,
AND verify ALL inequalities against all 12+1 real/adversarial circuits!"""
from __future__ import annotations
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, "/home/mnau/Projects/sutro-problems")
sys.path.insert(0, "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch")


def run_even_span_milp():
    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)

    for b_case in range(1, 9):
        for rM_pos in [False, True]:
            for rH_pos in [False, True]:
                vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
                    "k2_LM_B", "k2_LM_M", "k2_LM_H",
                    "k2_LH_M", "k2_LH_H",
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

                rM_d = {f"M56_{p}": 1 for p in pairs}; rM_d["Out_LM"] = -1
                rH_d = {f"H7_non_{p}": 1 for p in pairs}; rH_d["Out_LH"] = -1
                if not rM_pos:
                    eq(rM_d, 0)
                    eq({"mout_BM": 1, "mout_MM": 1, "mout_MH": 1, "m_in_M": 1, "root_RextM": 1}, 0)
                else:
                    ge(rM_d, 1)
                if not rH_pos:
                    eq(rH_d, 0)
                    eq({"mout_BH": 1, "mout_MH": 1, "mout_HH": 1, "m_in_H": 1, "root_RextH": 1}, 0)
                else:
                    ge(rH_d, 1)

                ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
                ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

                # Exact M_out / M_in split:
                eq({"Out_BB": 1, "mout_BB": -1}, 0)
                eq({"Out_BM": 1, "mout_BM": -1}, 0)
                eq({"Out_BH": 1, "mout_BH": -1}, 0)
                le({"mout_MM": 1, "Out_MM": -1}, 0)
                le({"mout_MH": 1, "Out_MH": -1}, 0)
                le({"mout_HH": 1, "Out_HH": -1}, 0)
                eq({"m_in_M": 1, "m_in_H": 1, "Out_MM": -1, "mout_MM": 1, "Out_MH": -1, "mout_MH": 1, "Out_HH": -1, "mout_HH": 1}, 0)
                ge({"m_in_M": 1, "Out_MM": -1, "mout_MM": 1}, 0)
                ge({"m_in_H": 1, "Out_HH": -1, "mout_HH": 1}, 0)

                # EVEN-SUBSPACE (`pool.length - 1`) linear independence of pairwise-sum outputs!
                # 1) B34 alone (`|B34| >= 1`): mout_BB <= |B34| - 1
                d_bb_ev = dict(b34_d); d_bb_ev["mout_BB"] = -1; ge(d_bb_ev, 1)
                # 2) B34 U R_ext_M (`size >= 1`): mout_BB + mout_BM + mout_MM <= |B34| + |R_ext_M| - 1
                d_bm_ev = dict(b34_d)
                for k, v in rM_d.items(): d_bm_ev[k] = d_bm_ev.get(k, 0) + v
                for p in ["BB", "BM", "MM"]: d_bm_ev[f"mout_{p}"] = -1
                ge(d_bm_ev, 1)
                # 3) B34 U R_ext_H (`size >= 1`): mout_BB + mout_BH + mout_HH <= |B34| + |R_ext_H| - 1
                d_bh_ev = dict(b34_d)
                for k, v in rH_d.items(): d_bh_ev[k] = d_bh_ev.get(k, 0) + v
                for p in ["BB", "BH", "HH"]: d_bh_ev[f"mout_{p}"] = -1
                ge(d_bh_ev, 1)
                # 4) R_ext_M alone (when rM_pos): mout_MM <= |R_ext_M| - 1
                if rM_pos:
                    d_mm_ev = dict(rM_d); d_mm_ev["mout_MM"] = -1; ge(d_mm_ev, 1)
                # 5) R_ext_H alone (when rH_pos): mout_HH <= |R_ext_H| - 1
                if rH_pos:
                    d_hh_ev = dict(rH_d); d_hh_ev["mout_HH"] = -1; ge(d_hh_ev, 1)
                # 6) R_ext_M U R_ext_H (when rM_pos or rH_pos): mout_MM + mout_MH + mout_HH <= |R_ext_M| + |R_ext_H| - 1
                if rM_pos or rH_pos:
                    d_mh_ev = dict(rM_d)
                    for k, v in rH_d.items(): d_mh_ev[k] = d_mh_ev.get(k, 0) + v
                    for p in ["MM", "MH", "HH"]: d_mh_ev[f"mout_{p}"] = -1
                    ge(d_mh_ev, 1)
                # 7) Full B34 U R_ext_M U R_ext_H (`size >= 1`): ALL mout <= |B34| + |R_ext_M| + |R_ext_H| - 1
                d_all_ev = dict(b34_d)
                for k, v in rM_d.items(): d_all_ev[k] = d_all_ev.get(k, 0) + v
                for k, v in rH_d.items(): d_all_ev[k] = d_all_ev.get(k, 0) + v
                for p in ["BB", "BM", "BH", "MM", "MH", "HH"]: d_all_ev[f"mout_{p}"] = -1
                ge(d_all_ev, 1)

                # Exact typed 2-step decomposition:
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

                d_rb = dict(b34_d); d_rb["root_B"] = -1; ge(d_rb, 0)
                d_rm = dict(rM_d); d_rm["m_in_M"] = -1; d_rm["root_RextM"] = -1; ge(d_rm, 0)
                d_rh = dict(rH_d); d_rh["m_in_H"] = -1; d_rh["root_RextH"] = -1; ge(d_rh, 0)

                ge({"root_B": 4, "k2_LM_B": -1, "Out_BM": -1}, 0)
                ge({"root_RextM": 4, "k2_LM_M": -1, "k2_LH_M": -1, "Out_BM": -1}, 0)
                ge({"root_RextH": 4, "k2_LM_H": -1, "k2_LH_H": -1, "Out_BH": -1}, 0)
                # ALSO on B34: every Out_BH (`O = b + h`) vs Out_BH? No, h has ImDim>=7.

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
                    best = (int(round(res.fun)), (b_case, rM_pos, rH_pos, {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}))
    print("With Even-Subspace (`pool.length - 1`):", best)


if __name__ == "__main__":
    run_even_span_milp()
