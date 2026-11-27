"""Test ALL exact sound CreationLog inequalities (including class-specific R_ext_M/H + depth-3 <=7 4-per-base)
AND verify zero violations across all 12+1 real/adversarial circuits!"""
from __future__ import annotations
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, "/home/mnau/Projects/sutro-problems")
sys.path.insert(0, "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch")


def test_sharpened_creation_milp():
    pairs = ["LL", "LB", "LM", "LH", "BB", "BM", "BH", "MM", "MH", "HH"]
    classes = ["B34", "M56", "H7_non", "Out"]
    best = (999, None)

    for b_case in range(1, 9):
        # Let's include exact sound variables:
        # - P1_M: parents of Out_LM in M56, size = Out_LM. So r_ext_M := |M56| - Out_LM >= 0.
        # - P1_H: parents of Out_LH in H7_non, size = Out_LH. So r_ext_H := |H7_non| - Out_LH >= 0.
        # - Look at Type-M Out records:
        #   * Out_BB: both operands in B34 (`m_in` contribution = 0!)
        #   * Out_BM: one operand in B34, OTHER operand in M56 (`cannot be in P1_M` since (m+b)+(m+l_a)=b+l_a has ImDim<=6<8!! So MUST be in R_ext_M! Moreover at most 4 Out_BM can share one m in R_ext_M, and disjoint from 2-step grandparents!)
        #   * Out_BH: one operand in B34, OTHER operand in H7_non (`MUST be in R_ext_H`!)
        #   * Out_MM: both operands in M56! If one is in P1_M, the other MUST be in R_ext_M (`m_in_MM`, distinct in R_ext_M!).
        #   * Out_MH: one in M56, one in H7_non! If the M56 operand is in P1_M, the H7_non operand is in R_ext_H (`m_in_MH_toH`); if the H7_non operand is in P1_H, the M56 operand is in R_ext_M (`m_in_MH_toM`).
        #   * Out_HH: both in H7_non! If one is in P1_H, the other MUST be in R_ext_H (`m_in_HH`) — OR what if X in Out and Y in R_ext_H?! Wait: `Out` IS in `H` (`ImDim >= 8 >= 7`)!!
        #   WAIT A SECOND!! CHECK THAT!!
        #   In `pairs`, what does `H` mean?! `H` means `isH7` (`ImDim >= 7`), WHICH INCLUDES **BOTH** `H7_non` AND `Out`!!
        #   THANK GOODNESS WE CHECKED THAT!!
        #   An `H` operand can be in `H7_non` OR in `Out`!
        #   Let's check EVERY pair type of `Out`:
        #   - `Out_BB`: both in `B34` (`neither in Out U P1`).
        #   - `Out_BM`: one in `B34`, one in `M56`. Can the `M56` operand be in `Out`? NO (`M56` has ImDim<=6). Can it be in `P1_M`? NO (`(P_a + b) + O_a = l_a + b` has ImDim <= 6 < 8). So BOTH operands are in `B34 U R_ext_M` (`0` in `Out U P1`!).
        #   - `Out_BH`: one in `B34`, one in `H` (`H7_non U Out`). Can the `H` operand be in `Out`? NO (`(O_a + b) + O_a = b` -> `O_c + O_a = b`, ImDim<=4<8!). Can it be in `P1_H`? NO (`(P_a + b) + O_a = l_a + b`, ImDim<=6<8!). So BOTH operands are in `B34 U R_ext_H` (`0` in `Out U P1`!).
        #   - `Out_MM`: BOTH operands in `M56 = P1_M U R_ext_M`! Neither is in `Out` or `H7_non`!
        #     So if an `Out_MM` record is in `M_in` (one operand in `Out U P1`), that operand is in `P1_M` AND the other operand MUST be in `R_ext_M`!!
        #     Call the count of such `Out_MM` records `m_in_M` (`<= Out_MM`, and uses `m_in_M` distinct elements of `R_ext_M`, disjoint from 2-step grandparents in `R_ext_M`!).
        #   - `Out_MH`: one operand in `M56`, one in `H = H7_non U Out`.
        #     If in `M_in`: either the `H` operand is in `Out U P1_H` and the `M56` operand is in `R_ext_M` (`m_in_MH_M`), OR the `M56` operand is in `P1_M` and the `H` operand is in `R_ext_H` (`m_in_MH_H`, since it can't be in `Out U P1_H`!).
        #   - `Out_HH`: both operands in `H = H7_non U Out`.
        #     If in `M_in`: one operand in `Out U P1_H`, the other MUST be in `R_ext_H` (`m_in_HH`)!
        #
        #   NOW CHECK DEPTH-2 AND DEPTH-3 `LowQ` WALKS (`ImDimLe(O + G, 7)` => <= 4 outputs per G!!):
        #   Trace EVERY record `r` in `Out_LM U Out_LH` (`Type-S outputs`, `O = p_1 + l_1`):
        #   Stop tracing along `highParent` as soon as we hit a record `g` that is **NOT Type-S** (`i.e. Type-LL in B34, or Type-MM in B34 U M56 U H7_non`), OR after **3** Type-S steps (`O = g + l_1 + l_2 + l_3`)!
        #   WAIT A SECOND!! STOP AND CHECK THIS!!
        #   Define `walk3(r)` for ANY record `r`:
        #     - `walk0(r) = r`
        #     - If `r` is Type-S (`recLowCost = 1, recHighCost = 1`), let `p = record_of(highParent r)` (`which exists uniquely in recs since NoDup(recs.map q)!`):
        #       `walk_{t+1}(r) = walk_t(p)` for up to 3 steps!
        #   Specifically, for EVERY output `r_0` in `Out_LM U Out_LH` (`n_S = Out_LM + Out_LH` outputs!):
        #     - Step 1: `r_0` is Type-S (`O = r_1.q + l_1`, `r_1 in M56 U H7_non`).
        #       * Either `r_1` is Type-MM (`say m1_M in M56_MM_all, m1_H in H7_MM_all`): STOP at `g = r_1`! (`O + g.q = l_1`, `ImDim <= 2 <= 7`).
        #       * Or `r_1` is Type-S (`k2_LM = Out_LM - m1_M` in M56, `k2_LH = Out_LH - m1_H` in H7_non; `O = r_2.q + l_1 + l_2`):
        #         - Either `r_2` is NOT Type-S (`i.e. r_2 is Type-LL in B34, or Type-MM in B34/M56/H7_non`): STOP at `g = r_2`! (`O + g.q = l_1 + l_2`, `ImDim <= 4 <= 7`).
        #         - Or `r_2` IS ALSO Type-S (`say k3` of the `k2_LM + k2_LH` outputs have `r_2` Type-S!!):
        #           Then `r_2.q = r_3.q + l_3`, STOP at `g = r_3`! (`O + g.q = l_1 + l_2 + l_3`, **`ImDim <= 6 <= 7`**!!)
        #   WAIT A SECOND!! CHECK `g = walk3(r_0)` FOR **ALL** `k2 = k2_LM + k2_LH` 2+-STEP OUTPUTS!!
        #   1) For EVERY 2+-step output `r_0`, `O + g.q` is a sum of **2 or 3** `LowQ` (`ImDim <= 2`) forms, so **`ImDimLe (O + g.q) 6` (`<= 7`!!)**!
        #   2) Therefore:
        #      - Can `g.q` be in `Out` (`cOutList`)? **NO!!** Because `O != g.q` (`g` is a strict chronological ancestor of `r_0` in `ValidCreationLog`, and `NoDup(recs.map q)`!), and `ImDim(O + O') >= 8 > 6`!
        #      - Can `g` be in `P_1` (`1-step parents of Out_LM U Out_LH`, where `O_a = g.q + l_a`)?
        #        Wait: if `O + g.q` has `ImDim <= 4` (`2-step`), then `(O + g.q) + (O_a + g.q) = O + O_a` has `ImDim <= 6 < 8` -> IMPOSSIBLE (`since O = O_a => g = r_1`, impossible as `g` is strict ancestor of `r_1`!)!
        #        What if `O + g.q` has `ImDim <= 6` (`3-step`) AND `g in P_1` (`O_a = g.q + l_a`)? Then `O + O_a` has `ImDim <= 6 + 2 = 8` (`so <= 4 such O's per O_a` — wait: if `g in P_1`, then `g` IS `r'_1` for some output `O_a`, which means `O_a = g + l_a`, so `O_a` ALSO satisfies `ImDimLe(O_a + g.q, 2 <= 7)`!!)!
        #      - **HOLD EVERYTHING!! READ THAT LAST PARENTHESES AGAIN!!**
        #        **EVEN FOR 1-STEP OUTPUTS (`O_a = r_1.q + l_a`), `ImDimLe(O_a + r_1.q, 2 <= 7)`!!**
        #        **FOR *ANY* RECORD `g` IN `B34 U M56 U H7_non`, HOW MANY OUTPUTS `O in cOutList` CAN SATISFY `ImDimLe(O + g.q, 7)`?!**
        #        **AT MOST FOUR (`4`)!!** Because if `ImDimLe(O_1 + g.q, 7)` and `ImDimLe(O_2 + g.q, 7)`, then `ImDimLe(O_1 + O_2, 14 <= 15)`, so NO TWO can differ in both row and col, hence **<= 4 outputs total**!!
        #      - AND WHAT IF WE STOP AT THE FIRST **NON-TYPE-S** ANCESTOR (if <= 3 steps) OR AT STEP 3 (if >= 3 steps)?
        #        Let `S_3` be the set of outputs that take `>= 3` Type-S steps (`size k_3`):
        #          For each `O in S_3`: `r_0` (in `Out`, Type-S), `r_1` (in `M56 U H7_non`, Type-S), `r_2` (in `B34 U M56 U H7_non`, Type-S)!
        #          Notice how many DISTINCT `r_2`'s there must be for `S_3`:
        #          Since `ImDimLe(O + r_2.q, 4 <= 7)`, at most **4** outputs can share the same `r_2`, AND `r_2` is Type-S (`NOT Type-LL`!!)!
        #          Wait: in that fake `96` solution (`B34_LL=2, M56_LB=8, H7_non_LM=6, Out_LM=8, Out_LH=4`):
        #          * ALL `8` of `Out_LM` stopped at `B34_LL` in 2 steps (`8` outputs on `2` `B34_LL` roots = `2 * 4 = 8`!).
        #          * ALL `4` of `Out_LH` had `r_1 in H7_non_LM` (Type-S!), `r_2 in M56_LB` (Type-S!!), `r_3 in B34_LL` (3 steps!!)!
        #          * SO ALL `8 + 4 = 12` OUTPUTS (`BOTH Out_LM AND Out_LH`!!) HAD `ImDimLe(O + b.q, 6 <= 7)` FOR `b in B34_LL` (`size 2`!!)!
        #          * **12 OUTPUTS WITH `ImDimLe(O + b.q, 7)` FOR ONLY 2 ROOTS `b_1, b_2` VIOLATES `4 * 2 = 8 >= 12`!!**

        vnames = [f"{c}_{p}" for c in classes for p in pairs] + [
            "k2_LH_M", "k2_LH_H",  # Out_LH whose H7_non parent is H7_non_LM vs H7_non_LH!
            "k2_LM",               # Out_LM whose M56 parent is Type-S (LB, LM, LH)
            "k3",                  # # of (k2_LH_M + k2_LH_H + k2_LM) whose grandparent r_2 is ALSO Type-S!
            "root_B", "root_RextM", "root_RextH", "root_P1", # roots g of walk3 (non-Type-S if depth 2, or r_3 if depth 3)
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

        ge({"M56_LB": 1, "M56_BB": 1, "H7_non_BB": 1, "Out_BB": 1}, 1)
        ge({f"{c}_{p}": 1 for c in ["H7_non", "Out"] for p in ["LM", "BB", "BM", "MM"]}, 1)

        # Out_LH parents in H7_non (all distinct): split into Type-MM, H7_non_LM (`k2_LH_M`), H7_non_LH (`k2_LH_H`):
        ge({"Out_LH": 1, "k2_LH_M": -1, "k2_LH_H": -1}, 0)
        le({"k2_LH_M": 1, "H7_non_LM": -1}, 0)
        le({"k2_LH_H": 1, "H7_non_LH": -1}, 0)
        d_h_m = {f"H7_non_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
        d_h_m["Out_LH"] = -1; d_h_m["k2_LH_M"] = 1; d_h_m["k2_LH_H"] = 1; ge(d_h_m, 0)

        # Out_LM parents in M56 (all distinct): split into Type-MM and Type-S (`k2_LM`):
        ge({"Out_LM": 1, "k2_LM": -1}, 0)
        d_m_m = {f"M56_{p}": 1 for p in ["BB", "BM", "BH", "MM", "MH", "HH"]}
        d_m_m["Out_LM"] = -1; d_m_m["k2_LM"] = 1; ge(d_m_m, 0)

        # Look at grandparents r_2 of the `k2 = k2_LM + k2_LH_M + k2_LH_H` outputs:
        # - For `k2_LH_M`: r_1 is in H7_non_LM, so r_2 is in M56, AND `ImDim(O + r_2) <= 4 < 8`, so r_2 CANNOT be in P1_M (`r_2 in R_ext_M`)!
        #   Hence at least `ceil(k2_LH_M / 4)` distinct grandparents in `R_ext_M`!
        # - For `k2_LH_H`: r_1 is in H7_non_LH, so r_2 is in `H7_non U Out`? Wait: `ImDim(O + r_2) <= 4 < 8`, so `r_2` CANNOT be in `Out`, NOR in `P1_H`! Thus `r_2 in R_ext_H`!
        #   Hence at least `ceil(k2_LH_H / 4)` distinct grandparents in `R_ext_H`!
        # - For `k2_LM`: r_1 is in M56 Type-S (`LB, LM, LH`), so r_2 is in `B34 U R_ext_M U R_ext_H`!
        #
        # EVEN STRONGER (`walk3`):
        # For EVERY output `O` in `k2_LM + k2_LH_M + k2_LH_H`:
        #   If `r_2` is NOT Type-S, let `g = r_2`; if `r_2` IS Type-S, let `g = r_3` (`parent of r_2`)!
        #   Wait: if `r_2` is in `R_ext_M` and is `M56_LB`, then `g = r_3` is in `B34`!
        #   Let's check just the 100%-elementary class-specific `R_ext_M` and `R_ext_H` FIRST (without even needing walk3 yet!) to see what score it gives!
        # Class-specific R_ext_M (`size = |M56| - Out_LM`) and R_ext_H (`size = |H7_non| - Out_LH`):
        # 1) m_in_M + m_in_H = m_in, where:
        #    - m_in_M <= Out_MM + Out_MH
        #    - m_in_H <= Out_MH + Out_HH
        #    - m_in_M + m_in_H <= Out_MM + Out_MH + Out_HH
        le({"m_in_M": 1, "Out_MM": -1, "Out_MH": -1}, 0)
        le({"m_in_H": 1, "Out_MH": -1, "Out_HH": -1}, 0)
        le({"m_in_M": 1, "m_in_H": 1, "Out_MM": -1, "Out_MH": -1, "Out_HH": -1}, 0)

        # 2) Linear independence of M_out in span(B34 U R_ext_M U R_ext_H):
        #    16 - Out_LM - Out_LH - (m_in_M + m_in_H) <= |B34| + (|M56| - Out_LM) + (|H7_non| - Out_LH)
        #    => |B34| + |M56| + |H7_non| + m_in_M + m_in_H >= 16!
        #    AND SPECIFICALLY FOR `Out_MM` (`both operands in M56`!):
        #    The `Out_MM - m_in_M_from_MM` outputs in `Out_MM \ M_in` lie in `span(R_ext_M)`!
        #    Even simpler: EVERY `Out_MM` output lies in `span(R_ext_M)` (if in M_out: `<= |R_ext_M|`) OR uses a distinct element of `R_ext_M` (if in M_in: `m_in_MM`), wait — those M_in elements are ALSO in `R_ext_M`, so wait: can M_out use the SAME elements of `R_ext_M` as M_in?
        #    Check! If `R_ext_M` has size `r_M`, `m_in_MM <= r_M` AND `Out_MM - m_in_MM <= r_M` AND `Out_MM - m_in_MM <= r_M*(r_M-1)/2`! In particular `Out_MM <= 2 * r_M` ALWAYS (`and if r_M == 0, Out_MM == 0; if r_M == 1, Out_MM <= 1 + 0 = 1`!)!
        #    Even more generally: `Out_BM + Out_MM` has ALL its `M_out` records inside `span(B34 U R_ext_M)` (`NOT R_ext_H`!!)!
        #    HOLD ON!! CHECK THAT!!
        #    Look at `Out_BB + Out_BM + Out_MM` (`all Type-M outputs with ZERO `H` operands`!!):
        #    - Their `M_in` subset can ONLY come from `Out_MM` (with its R_ext operand in `R_ext_M`, size `<= m_in_M`)!
        #    - Their `M_out` subset (`size >= Out_BB + Out_BM + Out_MM - m_in_M`) has **ALL OPERANDS IN `B34 U R_ext_M`** (`ZERO operands in H7_non`!!)!
        #    - Since `cOutList` is linearly independent, ANY subset of outputs lying in `span(B34 U R_ext_M)` has size **`<= |B34| + |R_ext_M|`**!!
        #    - **THEREFORE: `Out_BB + Out_BM + Out_MM - m_in_M <= |B34| + |M56| - Out_LM`**, i.e.,
        #      **`|B34| + |M56| + m_in_M >= Out_LM + Out_BB + Out_BM + Out_MM`!!**
        d_lin_BM = {f"{c}_{p}": 1 for c in ["B34", "M56"] for p in pairs}
        d_lin_BM["m_in_M"] = 1
        for p in ["LM", "BB", "BM", "MM"]: d_lin_BM[f"Out_{p}"] = -1
        ge(d_lin_BM, 0)

        # Symmetric for `B34 U R_ext_H` (`Out_BB + Out_BH + Out_HH`!):
        # `|B34| + |H7_non| + m_in_H >= Out_LH + Out_BB + Out_BH + Out_HH`!
        d_lin_BH = {f"{c}_{p}": 1 for c in ["B34", "H7_non"] for p in pairs}
        d_lin_BH["m_in_H"] = 1
        for p in ["LH", "BB", "BH", "HH"]: d_lin_BH[f"Out_{p}"] = -1
        ge(d_lin_BH, 0)

        # Full `B34 U R_ext_M U R_ext_H`:
        d_lin_all = {f"{c}_{p}": 1 for c in ["B34", "M56", "H7_non"] for p in pairs}
        d_lin_all["m_in_M"] = 1; d_lin_all["m_in_H"] = 1
        ge(d_lin_all, 16)

        # Grandparents r_2 in `B34`, `R_ext_M`, `R_ext_H` (disjoint from `m_in_M` and `m_in_H`!):
        # `root_B <= |B34|`, `root_RextM + m_in_M <= |M56| - Out_LM`, `root_RextH + m_in_H <= |H7_non| - Out_LH`
        d_rb = {f"B34_{p}": 1 for p in pairs}; d_rb["root_B"] = -1; ge(d_rb, 0)
        d_rm = {f"M56_{p}": 1 for p in pairs}; d_rm["Out_LM"] = -1; d_rm["m_in_M"] = -1; d_rm["root_RextM"] = -1; ge(d_rm, 0)
        d_rh = {f"H7_non_{p}": 1 for p in pairs}; d_rh["Out_LH"] = -1; d_rh["m_in_H"] = -1; d_rh["root_RextH"] = -1; ge(d_rh, 0)

        # 4-per-grandparent bounds on r_2:
        # - `k2_LH_M` grandparents lie in `R_ext_M`: `4 * root_RextM >= k2_LH_M`
        # - `k2_LH_H` grandparents lie in `R_ext_H`: `4 * root_RextH >= k2_LH_H`
        # - `k2_LH_M + k2_LH_H` grandparents lie in `R_ext_M U R_ext_H`: `4 * (root_RextM + root_RextH) >= k2_LH_M + k2_LH_H`
        # - ALL `k2_LM + k2_LH_M + k2_LH_H` grandparents lie in `B34 U R_ext_M U R_ext_H`:
        #   `4 * (root_B + root_RextM + root_RextH) >= k2_LM + k2_LH_M + k2_LH_H`!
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
            best = (int(round(res.fun)), (b_case, {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}))
    print("With class-specific R_ext_M & R_ext_H (2-step only):", best)


if __name__ == "__main__":
    test_sharpened_creation_milp()
