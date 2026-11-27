"""Test N_2(Out) + Even-Subspace (`pool.length - 1`) in MILP, AND run a quick CP-SAT search
over small formal-wedge DAGs to see what actual DAGs exist below 108!"""
from __future__ import annotations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from ortools.sat.python import cp_model


def test_n2_milp():
    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)

    for b_case in range(1, 9):
        for rM_pos in [False, True]:
            for rH_pos in [False, True]:
                # Note on `m_in` injectivity with N_2(Out):
                # Wait: check if two `M_in` outputs `O_c = x_1 + R` and `O_d = x_2 + R` (`x_1, x_2 in N_2(Out)`) could share `R in R_far`:
                # Earlier for `P_1 U Out`, `{c, i1} == {d, i2}` (`c=i2, d=i1`) was impossible ONLY if `x_1 = O_d` (`created before O_c`) and `x_2 = O_c` (`created before O_d`)!
                # Wait: what if `O_d` is created FIRST, then `x_1 = O_d + l_1` (`child of O_d in N_2(Out)`!), then `O_c = x_1 + R = O_d + l_1 + R`,
                # AND earlier `O_d` was `x_2 + R`?! Still impossible if `x_2` needed `O_c` (`which wasn't created yet when O_d was created!`)!
                # WAIT A SECOND!! CHECK THAT CHRONOLOGICAL ORDER!!
                # For ANY `x in N_2(Out)` associated to unique output `O_{i(x)}`:
                # - Either `x = P_{i(x)}` (`1-step parent of O_{i(x)}`, which is in `type1`, whereas `O_c, O_d` are in `type2`, so `i(x) not in {c, d}`!!),
                # - Or `x = O_{i(x)}` (`created AT O_{i(x)}`),
                # - Or `x` is NOT `P_{i(x)}` and NOT `O_{i(x)}`: could `x` be created BEFORE `O_{i(x)}` (`e.g. O_{i(x)} = x + b`? No, ImDim(x+O)<=2! Could `O_{i(x)} = y + z` while earlier `x` just happened by coincidence to have `ImDim(x + O_{i(x)}) <= 2`?!)?
                # CAREFUL!! Thank goodness we checked that!! Keep `P_1 U Out` for `m_in` (where chronological order is 100% automatic!),
                # AND simply count `c1_H` = number of `H7_non_LH` records whose `highParent` is in `Out`!
                # Wait: for ANY `h in H7_non_LH` whose `highParent` is in `Out` (`h = O_a + l_0`), `h` CANNOT be:
                #   - in `P_{1,H}` (`if O_b = h + l_b = O_a + l_0 + l_b`, then `ImDim(O_b + O_a) <= 4 <= 7` => `O_b = O_a`, impossible since `O_a` is strict ancestor of `h` which is strict ancestor of `O_b`!!),
                #   - a 2-step grandparent in `root_RextH` (`ImDim(O_d + O_a) <= 6 <= 7`, impossible!),
                #   - an `Out_BH` parent (`ImDim(O_d + O_a) <= 6 <= 7`, impossible!),
                #   - an operand in `mout_HH` or `mout_MH` WITH another `c1` element, OR wait: if `R_ext_H` has `rH_pos == True` (`at least 1 element in R_far_H`!), how can `R_far_H` get its FIRST element?!
                #     Either from `H7_non_LM / BB / BM / BH / MM / MH / HH`, OR from `H7_non_LH` whose `highParent` is in `P_{1,H}` (`say h = P_a + l_0 = O_a + l_a + l_0`) or in `c1_H` (`h = (O_a + l_0) + l_1`) — both of which require AT LEAST ONE EXTRA `H7_non_LH` (`c1_H >= 1` if from Out, or `Out_LH >= 1` if from `P_{1,H}`)!
                vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
                    "k2_LM_B", "k2_LM_M", "k2_LM_H",
                    "k2_LH_M", "k2_LH_H",
                    "c1_M", "c1_H",  # Type-S records in M56_LH / H7_non_LH whose highParent is in Out!
                    "root_B", "root_RfarM", "root_RfarH",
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

                # C1 := {r in M56_LH U H7_non_LH : highParent(r) in Out}!
                # Notice C1 is 100% DISJOINT from P_1 (since r in C1 has highParent O_a created BEFORE r, so if r = highParent(O_b), O_b != O_a and ImDim(O_b + O_a) <= 4 <= 7, impossible!)!
                # AND every r in C1 has `r.q = O_a + l_0` where `O_a` was created STRICTLY BEFORE `r`!
                # So `P_1 U Out U C_1` STILL HAS STRICT CHRONOLOGICAL ORDER (`x in C_1` created AFTER `O_{i(x)}`, `x in Out` AT `O_{i(x)}`, `x in P_1` for `i(x) in type1`!!)!
                # CHECK THAT CHRONOLOGICAL FACT FOR `P_1 U Out U C_1`:
                # Suppose `r_c, r_d in type2` (`neither c nor d is in type1`!) have `O_c = x_1 + R` and `O_d = x_2 + R` with `x_1, x_2 in P_1 U Out U C_1`!
                # Could `{c, i(x_1)} == {d, i(x_2)}` (`i.e. i(x_1) = d and i(x_2) = c`)?!
                # Since `c, d in type2`, NEITHER `x_1` nor `x_2` can be in `P_1`!
                # So `x_1 in Out U C_1` (`created AT OR AFTER O_d`, and STRICTLY BEFORE `O_c` => `O_d` created STRICTLY BEFORE `O_c`!),
                # AND `x_2 in Out U C_1` (`created AT OR AFTER O_c`, and STRICTLY BEFORE `O_d` => `O_c` created STRICTLY BEFORE `O_d`!) -> **CYCLE, 100% IMPOSSIBLE!!**
                # **BINGO!! `P_1 U Out U C_1` PRESERVES 100% EXACT CHRONOLOGICAL ACYCLICITY!!**
                le({"c1_M": 1, "M56_LH": -1}, 0)
                le({"c1_H": 1, "H7_non_LH": -1}, 0)
                rM_d = {f"M56_{p}": 1 for p in pairs}; rM_d["Out_LM"] = -1; rM_d["c1_M"] = -1
                rH_d = {f"H7_non_{p}": 1 for p in pairs}; rH_d["Out_LH"] = -1; rH_d["c1_H"] = -1

                # First record in H7_non (`if |H7_non| >= 1`): if ALL non-LH H7_non are 0, then the FIRST H7_non record MUST be in `c1_H` (`highParent in Out`)!!
                # i.e. if `H7_non_LH >= 1` and `H7_non_LM + BB + BM + BH + MM + MH + HH == 0`, then `c1_H >= 1`!
                # Linear inequality: `H7_non_LM + BB + BM + BH + MM + MH + HH + c1_H >= 1` WHENEVER `|H7_non| >= 1` (e.g. when `rH_pos` or `Out_LH >= 1`):
                if rH_pos:
                    d_first_h7non = {f"H7_non_{p}": 1 for p in ["LM", "BB", "BM", "BH", "MM", "MH", "HH"]}
                    d_first_h7non["c1_H"] = 1
                    ge(d_first_h7non, 1)

                if not rM_pos:
                    eq(rM_d, 0)
                    eq({"mout_BM": 1, "mout_MM": 1, "mout_MH": 1, "m_in_M": 1, "root_RfarM": 1}, 0)
                else:
                    ge(rM_d, 1)
                if not rH_pos:
                    eq(rH_d, 0)
                    eq({"mout_BH": 1, "mout_MH": 1, "mout_HH": 1, "m_in_H": 1, "root_RfarH": 1}, 0)
                else:
                    ge(rH_d, 1)

                ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
                ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

                eq({"Out_BB": 1, "mout_BB": -1}, 0)
                eq({"Out_BM": 1, "mout_BM": -1}, 0)
                eq({"Out_BH": 1, "mout_BH": -1}, 0)
                le({"mout_MM": 1, "Out_MM": -1}, 0)
                le({"mout_MH": 1, "Out_MH": -1}, 0)
                le({"mout_HH": 1, "Out_HH": -1}, 0)
                eq({"m_in_M": 1, "m_in_H": 1, "Out_MM": -1, "mout_MM": 1, "Out_MH": -1, "mout_MH": 1, "Out_HH": -1, "mout_HH": 1}, 0)
                ge({"m_in_M": 1, "Out_MM": -1, "mout_MM": 1}, 0)
                ge({"m_in_H": 1, "Out_HH": -1, "mout_HH": 1}, 0)

                # Even-Subspace (`pool.length - 1`):
                d_bb_ev = dict(b34_d); d_bb_ev["mout_BB"] = -1; ge(d_bb_ev, 1)
                d_bm_ev = dict(b34_d)
                for k, v in rM_d.items(): d_bm_ev[k] = d_bm_ev.get(k, 0) + v
                for p in ["BB", "BM", "MM"]: d_bm_ev[f"mout_{p}"] = -1
                ge(d_bm_ev, 1)
                d_bh_ev = dict(b34_d)
                for k, v in rH_d.items(): d_bh_ev[k] = d_bh_ev.get(k, 0) + v
                for p in ["BB", "BH", "HH"]: d_bh_ev[f"mout_{p}"] = -1
                ge(d_bh_ev, 1)
                if rM_pos:
                    d_mm_ev = dict(rM_d); d_mm_ev["mout_MM"] = -1; ge(d_mm_ev, 1)
                if rH_pos:
                    d_hh_ev = dict(rH_d); d_hh_ev["mout_HH"] = -1; ge(d_hh_ev, 1)
                if rM_pos or rH_pos:
                    d_mh_ev = dict(rM_d)
                    for k, v in rH_d.items(): d_mh_ev[k] = d_mh_ev.get(k, 0) + v
                    for p in ["MM", "MH", "HH"]: d_mh_ev[f"mout_{p}"] = -1
                    ge(d_mh_ev, 1)
                d_all_ev = dict(b34_d)
                for k, v in rM_d.items(): d_all_ev[k] = d_all_ev.get(k, 0) + v
                for k, v in rH_d.items(): d_all_ev[k] = d_all_ev.get(k, 0) + v
                for p in ["BB", "BM", "BH", "MM", "MH", "HH"]: d_all_ev[f"mout_{p}"] = -1
                ge(d_all_ev, 1)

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
                d_rm = dict(rM_d); d_rm["m_in_M"] = -1; d_rm["root_RfarM"] = -1; ge(d_rm, 0)
                d_rh = dict(rH_d); d_rh["m_in_H"] = -1; d_rh["root_RfarH"] = -1; ge(d_rh, 0)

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
    print("With P1 U Out U C1 + Even-Subspace:", best)


if __name__ == "__main__":
    test_n2_milp()
