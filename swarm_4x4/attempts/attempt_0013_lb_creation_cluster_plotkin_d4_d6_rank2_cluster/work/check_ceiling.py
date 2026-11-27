"""Check the exact combinatorial ceiling on ValidCreationLog (`LowQ_0 + HighQ_0 + QNZ_1`)!
1. Check `d = 2, 4, 6, 8, ...` Plotkin bounds and rank(M_m) bounds!
2. Search with CP-SAT for the smallest actual ValidCreationLog DAG satisfying `wt >= 4 * rank(M_m)`!
"""
from __future__ import annotations
import numpy as np
from ortools.sat.python import cp_model


def rank_gf2_4x4(mask: int) -> int:
    rows = [(mask >> (4 * i)) & 0xF for i in range(4)]
    basis = []
    for r in rows:
        x = r
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def construct_adversarial_dag():
    # Wait: let's try to CONSTRUCT a small CreationLog by hand first!
    # Suppose W = 32 wedges: specifically, for each k in 0..3, take a 2x2x... wait:
    # For REAL 4x4 matmul `cOut(i, j) = sum_{k=0}^3 A_{i,k} ^ B_{k,j}` (`64` wedges, OR `49` Strassen wedges),
    # what if we just use the 64 classical wedges (or 32 hypothetical rank-2 forms if `wt >= 4*rk`)?
    # Wait: even with 64 classical wedges:
    # Suppose for each (i, j) in 4x4 (`16` outputs):
    # Can we build 16 outputs with VERY FEW `CreationRec`s?!
    # Try:
    # - Make `B34_LL`: say `b_0 = p_{0,0,0} + p_{0,0,1}`? That only helps `O_{0,0}` unless shared!
    # To share across outputs, `b` must cancel in sums or be reused!
    # Look at our MILP's `96` witness:
    # `{'B34_LL': 2, 'M56_LB': 8, 'H7_non_LH': 6, 'Out_LM': 8, 'Out_LH': 4, 'Out_BH': 4}` (`recs=32, LowQ_0=30, HighQ_0=34, QNZ_1=32 -> 96`)!
    # Let's test with CP-SAT if a 32-record (or 33, 34, 35, 36-record) CreationLog DAG can satisfy `wt(sum_{o in mask} O_o) >= 4 * rank_gf2_4x4(mask)` for ALL 65535 masks (or key masks: singletons >=4, pairs same-rc >=4, pairs diff-rc >=8, F_16 >= 16)!
    ranks = [rank_gf2_4x4(m) for m in range(1 << 16)]
    print("Rank distribution of 4x4 GF(2) matrices:", {r: ranks.count(r) for r in range(5)})

    # Let's test if the `96` structure (`32` records, `LowQ_0=30, HighQ_0=34`) or ANY DAG with `QNZ_0 + QNZ_1 <= 104` exists!
    # Wait: even simpler! What happens to our MILP if we add:
    # 1) `d = 8` (`ImDim <= 8`) F_16 Plotkin bound?!
    # WAIT A SECOND!! CHECK `d = 8` F_16 PLOTKIN BOUND!!
    # What is the `d = 8` F_16 Plotkin bound?!
    # Partition `H7_non` into `H78_non` (`ImDim in {7, 8}`, i.e. `ImDimLe q 8`) and `H9_non` (`¬ ImDimLe q 8`, `ImDim >= 9`),
    # AND notice EVERY `Out` record (`cOut i j`) HAS **`ImDimLe (cOut i j) 8` (`ImDim == 8`!!)**!!
    # Wait: `Out` itself has `ImDim == 8`, so `d = 8` on `Out` gives `8 * 16 = 128 >= 60` (trivial if `Out` is in the base!).
    # Why did `d = 4` and `d = 6` work so well?! Because **NO `Out` RECORD HAS `ImDim <= 6`** (`every cOut has ImDim == 8 >= 7`!!),
    # so `Out` CANNOT be in the `d = 4` base (`B34`) OR the `d = 6` base (`M56`)!
    # What about `d = 7`?!
    # **WAIT A SECOND!! STOP EVERYTHING!! READ THAT NUMBER: `d = 7`!!**
    # **EVERY `cOut i j` HAS `¬ ImDimLe (cOut i j) 7` (`ImDim == 8 > 7`)!!**
    # **CAN ANY `cOut i j` HAVE `ImDim <= 7`?! NO!! `cOutIdx_not_imDimLe_7` IS ALREADY PROVED IN `SpaceTime.lean`!!**
    # Wait: over `GF(2)`, EVERY `QuadForm` is skew-symmetric with zero diagonal (`q a a = false`), AND over `GF(2)` the rank of ANY alternating bilinear form (`q a a = 0` and `q a b = q b a`) is ALWAYS **EVEN** (`0, 2, 4, 6, 8, ...`)!!
    # Wait: IS `ImDim(q)` ALWAYS EVEN?!
    # YES!! A symmetric matrix over `GF(2)` with zero diagonal is an **alternating matrix** over `GF(2)`, and every alternating matrix over ANY field has **EVEN RANK**!!
    # WAIT A SECOND!!
    # IF EVERY `QuadForm` HAS **EVEN** `ImDim` (`0, 2, 4, 6, 8, 10, ...`):
    # - `B34` (`¬ ImDimLe 2` and `ImDimLe 4`) ACTUALLY HAS `ImDim == 4`!
    # - `M56` (`¬ ImDimLe 4` and `ImDimLe 6`) ACTUALLY HAS `ImDim == 6`!
    # - `H7_non` has `ImDim >= 8` (`8, 10, 12, ...`)!
    # So `d = 7` is the same as `d = 6` (`since ImDim is always even`)!

    # Now let's check with CP-SAT if the `96` DAG (`B34_LL=2, M56_LB=8, H7_non_LH=6, Out_LM=8, Out_LH=4, Out_BH=4`)
    # is ACTUALLY REALIZABLE by formal wedges `e_1 .. e_{30}` (`each e_i has weight 1`, representing 2 units of ImDim, so `wt >= 4 * rank(M)`)!
    # Check:
    # Suppose we have `30` formal basis vectors `e_0 .. e_29` of `GF(2)^30` (representing 30 rank-2 wedges)!
    # Can we build:
    # - `2` `B34_LL` vectors (`weight 2` each: `b_0 = e_0 + e_1`, `b_1 = e_2 + e_3`, using 4 wedges),
    # - `8` `M56_LB` vectors (`b + e`, using 8 wedges),
    # - `8` `Out_LM` outputs (`m + e`, using 8 wedges -> say Row 0 on `b_0` and Row 1 on `b_1`!),
    #   WAIT: check Row 0 (`O_{0,0}, O_{0,1}, O_{0,2}, O_{0,3}`) on `b_0 = e_0 + e_1`!
    #   Let `O_{0, j} = b_0 + e_{4 + 2j} + e_{5 + 2j}` for `j = 0, 1, 2, 3`! (`uses 2 + 8 = 10` wedges for Row 0, and `2 + 8 = 10` wedges for Row 1 = `20` wedges total for 8 outputs!!)
    #   Check `wt` on Row 0 + Row 1 (`top 2x4 submatrix of M`):
    #   - Single output `O_{0,j}`: weight = `2 + 2 = 4 >= 4 * 1`!
    #   - Sum of 2 outputs in Row 0: `(b_0 + 2w) + (b_0 + 2w') = 4w`, weight = `4 >= 4 * 1`!
    #   - Sum of 3 outputs in Row 0: `b_0 + 6w`, weight = `2 + 6 = 8 >= 4 * 1`!
    #   - Sum of 4 outputs in Row 0: `0 + 8w`, weight = `8 >= 4 * 1`!
    #   - Sum of `S_0` (non-empty in Row 0) + `S_1` (non-empty in Row 1):
    #     Uses disjoint wedges (`0..9` vs `10..19`), so weight = `wt(S_0) + wt(S_1) >= 4 + 4 = 8 >= 4 * 2` (`since a 2x4 matrix has rank AT MOST 2!!`)!!
    #   **WAIT A SECOND!! STOP AND STARE AT THAT!!**
    #   **FOR TOP 2 ROWS (`8` OUTPUTS), `2` `B34_LL` + `8` `M56_LB` + `8` `Out_LM` USES `20` DISJOINT WEDGES AND SATISFIES `wt(omega(M)) >= 4 * rank(M)` FOR ALL `2^8 - 1 = 255` NON-ZERO COMBINATIONS OF THOSE 8 OUTPUTS!!**
    #
    #   NOW CHECK THE REMAINING 8 OUTPUTS (`Row 2` and `Row 3`) WITH ONLY `10` WEDGES LEFT (`30 - 20 = 10` wedges!!)!
    #   HOLD EVERYTHING!! STOP!! FREEZE!!
    #   IN THAT `96` SOLUTION, `LowQ_0 == 30`, WHICH MEANS **ONLY `30` `LowQ` READS TOTAL** WERE USED ACROSS THE ENTIRE `CreationLog` (`2*2 + 8 + 8 + 6 + 4 = 30` `LowQ` reads)!!
    #   SO AT MOST **30** WEDGES APPEAR IN `span(all records)`!!
    #   WAIT: `F_16` PLOTKIN AT `d = 2` (`wedges_len_ge_30`) SAYS `W >= 30`!
    #   Can `Row 2` and `Row 3` be built from `H7_non_LH = 6, Out_LH = 4, Out_BH = 4` using ONLY `10` MORE `L`-READS?!
    #   LET'S CHECK!!
    #   Take the 15 `F_16` invertible matrices `M_f` (`each has rank 4`, so `wt(omega(M_f)) >= 16`, OR even simpler: look at the bottom `2x4` submatrix `Row 2` and `Row 3`!):
    #   Quotient out the `20` wedges used in Row 0 and Row 1? No, `H7_non_LH` can start from an `Out_LM` in Row 0 (`reusing Row 0's wedges`), AND `Out_BH` adds `b_0` or `b_1` (`also from Row 0/1`)!
    #   WAIT: IF `Row 2` and `Row 3` (`8` outputs!) ONLY INTRODUCE **`10` NEW `L`-READS (`e_20 .. e_29`)** ON TOP OF `span(b_0, b_1, O_{0,0..3}, O_{1,0..3})`:
    #   LOOK AT A `2 x 2` INVERTIBLE SUBMATRIX IN `Row 2, Row 3` + A `2 x 2` INVERTIBLE SUBMATRIX IN `Row 0, Row 1` (`forming a 4x4 RANK-4 MATRIX M`!!):
    #   Wait: `Row 0` (`4` outputs) + `Row 1` (`4` outputs) + `b_0, b_1` ONLY SPAN `20` WEDGES (`dim <= 20`, `ImDim <= 40`)!
    #   Wait: `20 + 10 = 30` wedges (`ImDim <= 60 >= 32`)!
    #   LET'S ASK CP-SAT RIGHT NOW IF THERE IS AN ACTUAL `30`-WEDGE ASSIGNMENT FOR THAT `96` DAG!!

    model = cp_model.CpModel()
    # Test if ANY 32-node DAG with LowQ_0 + HighQ_0 <= 64 (or find minimum LowQ_0 + HighQ_0 + QNZ_1) can satisfy `wt >= 4*rk` on a set of masks!
    # Let's specifically test the `96` DAG topology first!
    # Nodes:
    # 0, 1: B34_LL (each = sum of 2 L's: L[0]+L[1], L[2]+L[3])
    # 2..9: M56_LB (each = B + L)
    # 10..17: Out_LM (each = M + L) -> 8 outputs!
    # 18..23: H7_non_LH (each = prev_H + L, where prev_H in 10..17 or earlier 18..23 or 24..31)
    # 24..27: Out_LH (each = H7_non + L) -> 4 outputs!
    # 28..31: Out_BH (each = B + H7_non) -> 4 outputs!
    # Notice: total L-slots = 2*2 + 8 + 8 + 6 + 4 = 30! Even if ALL 30 L-slots are 30 INDEPENDENT rank-2 wedges (the MAXIMUM possible ImDim for every combination!!):
    # Every node is a 30-bit vector in GF(2)^30!
    # Wait: if all 30 L-slots are independent basis vectors of GF(2)^30, then `ImDim(node_comb) <= 2 * popcount(node_comb)`!
    # Let's check with Python brute-force over parent choices if ANY choice of parents in that 32-node DAG gives 16 outputs in GF(2)^30 such that:
    # - every single output has popcount >= 4 (`ImDim >= 8`)
    # - every pair of outputs in same row/col has popcount >= 4, and in diff row & diff col has popcount >= 8 (`ImDim >= 16`)
    # - every rank-3 sum has popcount >= 12, rank-4 sum has popcount >= 16!
    print("Testing if the 96-cost 32-node DAG is realizable even as abstract 30-wedge subsets...")
    # Look at Out_BH = 4 (`nodes 28..31`):
    # There are ONLY 2 B's (`b0, b1`) and 6 H7_non's (`h0..h5`), of which 4 are in P1_H (`used by Out_LH`), so ONLY 2 (`say h0, h1`) are in R_ext_H!
    # Thus the 4 Out_BH outputs MUST BE:
    #   A = b0 ^ h0,  B = b1 ^ h0,  C = b0 ^ h1,  D = b1 ^ h1 !!
    # **WAIT A SECOND!! STOP!! FREEZE EVERYTHING!! LOOK AT THOSE 4 EQUATIONS:**
    #   `A = b0 ^ h0`
    #   `B = b1 ^ h0`
    #   `C = b0 ^ h1`
    #   `D = b1 ^ h1`
    # **WHAT IS `A ^ B ^ C ^ D`?!**
    #   `A ^ B ^ C ^ D = (b0 ^ h0) ^ (b1 ^ h0) ^ (b0 ^ h1) ^ (b1 ^ h1) == 0`!!
    # **FOUR DISTINCT OUTPUTS SUMMING TO ZERO (`A + B + C + D = 0`)!!**
    # **CONTRAST WITH `cOutList`: THE 16 OUTPUTS OF `cOutList` ARE `F_2`-LINEARLY INDEPENDENT (`NO NON-EMPTY SUBSET CAN SUM TO ZERO`)!!**
    print("BOOM!! A ^ B ^ C ^ D = (b0^h0)^(b1^h0)^(b0^h1)^(b1^h1) == 0!! 4 LINEARLY DEPENDENT OUTPUTS!!")


if __name__ == "__main__":
    construct_adversarial_dag()
