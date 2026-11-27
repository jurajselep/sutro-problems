"""Find the minimal subset of constraints for QNZ_0 + QNZ_1 >= 96 (and check if 97+ is reachable)."""
from __future__ import annotations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def check_minimal_96():
    # Let's test ONLY:
    # 1) LowQ_0 >= 30, LowQ_0 >= sum recLowCost, HighQ_0 >= sum recHighCost
    # 2) QNZ_1 >= |recs|, 2 * QNZ_1 >= 30 + HighQ_0
    # 3) Partition recs into B34, M56, H7_non, Out (|Out| = 16, |B34| >= 1)
    # 4) ImDim arithmetic:
    #    - M56, H7_non, Out have 0 Type-LL (`recLowCost <= 1`, i.e. `recHighCost >= 1`)!
    #    - Out Type-S (`recLowCost == 1, recHighCost == 1`, size `n_S`): `highParent` has `isH5` and `∉ cOutList`,
    #      so `highParent` injects into `M56 ++ H7_non` (`P_1`, size `n_S`)!
    # 5) `R_ext := (M56 ++ H7_non) \ P_1` (size `|M56| + |H7_non| - n_S`):
    #    Split `Out` Type-MM (`size 16 - n_S`) into:
    #    - `M_in` (`at least one operand in Out U P_1`): the OTHER operand MUST lie in `R_ext`, injectively (`m_in` distinct elements of `R_ext`)!
    #    - `M_out` (`size 16 - n_S - m_in`): BOTH operands lie in `B34 ++ R_ext`!
    #      * Linear independence (`or Even-Subspace`): `16 - n_S - m_in <= |B34| + |R_ext| - 1` (`=> |B34| + |M56| + |H7_non| + m_in >= 17`!)
    # 6) 2-step Type-S outputs (`size k_2` among `n_S`, where `n_S - k_2 <= #(Type-MM in M56 ++ H7_non)`):
    #    - Every 2-step output has grandparent `G in B34 ++ R_ext`, DISJOINT from the `m_in` elements of `R_ext`!
    #    - At most 4 2-step outputs share the SAME `G` (`4 * (|B34| + |R_ext| - m_in) >= k_2`!)
    # 7) `d = 4` F_16 Plotkin: `4 * |B34| + 2 * #(Type-S in M56 ++ H7_non ++ Out) >= 60`!
    #
    # WAIT A SECOND!! CHECK THAT 7-ITEM LIST — IT DOESN'T EVEN SPLIT `M56` FROM `H7_non` (`JUST H5_non = M56 ++ H7_non`!!)!!
    # HOLD EVERYTHING!! TEST IF `H5_non` ALONE (WITHOUT EVEN SPLITTING `M56` AND `H7_non`, WITHOUT `d = 6` PLOTKIN, WITHOUT `b_case`!) GIVES `96` OR EVEN `97` WITH `>= 17` (EVEN-SUBSPACE)!!

    # Variables with ONLY B34, H5_non, Out (`3` classes, `3` types per class: LL, S, MM!!):
    # - B34: b_LL, b_S, b_MM
    # - H5_non: h_S, h_MM  (`h_LL == 0` since ImDim(q1+q2) <= 4!)
    # - Out: o_S, o_MM     (`o_LL == 0`, `o_S + o_MM == 16`)
    # Auxiliary: k2 (`2-step outputs`), m_in (`Type-MM outputs with an operand in Out U P_1`)
    vnames = ["b_LL", "b_S", "b_MM", "h_S", "h_MM", "o_S", "o_MM", "k2", "m_in", "LowQ_0", "HighQ_0", "QNZ_1"]
    nV = len(vnames); idx = {nm: i for i, nm in enumerate(vnames)}

    for use_even_17 in [False, True]:
        rows, ubs = [], []
        def ge(d, rhs):
            r = np.zeros(nV)
            for k, v in d.items(): r[idx[k]] = -float(v)
            rows.append(r); ubs.append(-float(rhs))
        def le(d, rhs): ge({k: -v for k, v in d.items()}, -rhs)
        def eq(d, rhs): ge(d, rhs); le(d, rhs)

        eq({"o_S": 1, "o_MM": 1}, 16)
        ge({"b_LL": 1}, 1)
        # Note: in o_S, can highParent be in B34? NO (`4 + 2 = 6 < 8`)! So ALL o_S parents are in H5_non (`P_1`, size `o_S`)!
        # Non-2-step o_S (`o_S - k2`) have Type-MM parents in H5_non (`<= h_MM`):
        ge({"o_S": 1, "k2": -1}, 0)
        ge({"h_MM": 1, "o_S": -1, "k2": 1}, 0)
        # m_in <= o_MM, and m_in <= |R_ext| = h_S + h_MM - o_S:
        ge({"o_MM": 1, "m_in": -1}, 0)
        ge({"h_S": 1, "h_MM": 1, "o_S": -1, "m_in": -1}, 0)
        # 4-per-base on `B34 U (R_ext \ M_in)`: `4 * (|B34| + |H5_non| - o_S - m_in) >= k2`!
        ge({"b_LL": 4, "b_S": 4, "b_MM": 4, "h_S": 4, "h_MM": 4, "o_S": -4, "m_in": -4, "k2": -1}, 0)
        # Linear independence of M_out (`o_MM - m_in`) in `B34 U R_ext`:
        # `o_MM - m_in <= |B34| + (|H5_non| - o_S) - (1 if use_even_17 else 0)`
        # Since `o_S + o_MM = 16`, this is `|B34| + |H5_non| + m_in >= 16` (or `17` with Even-Subspace!!):
        ge({"b_LL": 1, "b_S": 1, "b_MM": 1, "h_S": 1, "h_MM": 1, "m_in": 1}, 17 if use_even_17 else 16)
        # d = 4 F_16 Plotkin: `4 * |B34| + 2 * (h_S + o_S) >= 60` (`=> 2 * |B34| + h_S + o_S >= 30`):
        ge({"b_LL": 2, "b_S": 2, "b_MM": 2, "h_S": 1, "o_S": 1}, 30)

        # Costs:
        ge({"LowQ_0": 1}, 30)
        ge({"LowQ_0": 1, "b_LL": -2, "b_S": -1, "h_S": -1, "o_S": -1}, 0)
        ge({"HighQ_0": 1, "b_S": -1, "b_MM": -2, "h_S": -1, "h_MM": -2, "o_S": -1, "o_MM": -2}, 0)
        ge({"QNZ_1": 1, "b_LL": -1, "b_S": -1, "b_MM": -1, "h_S": -1, "h_MM": -1, "o_S": -1, "o_MM": -1}, 0)
        ge({"QNZ_1": 2, "HighQ_0": -1}, 30)

        c_sum = np.zeros(nV); c_sum[idx["LowQ_0"]] = 1; c_sum[idx["HighQ_0"]] = 1; c_sum[idx["QNZ_1"]] = 1
        res = milp(c=c_sum, integrality=np.ones(nV), bounds=Bounds(0, np.inf),
                   constraints=LinearConstraint(np.array(rows), -np.inf, np.array(ubs)))
        sol = {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}
        print(f"3-Class (B34, H5_non, Out) ONLY | use_even_17={use_even_17}: QNZ_0+QNZ_1 >= {int(round(res.fun))} (+{int(round(res.fun))-93}): {sol}")


if __name__ == "__main__":
    check_minimal_96()
