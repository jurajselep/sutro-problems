import sys, io, contextlib
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from ortools.sat.python import cp_model

sys.path.insert(0, "/home/mnau/Projects/sutro-problems")
sys.path.insert(0, "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch")
import testbed as tb
from final_synthesis_milp import load_all_12_circuits
from finalize_wave4_bounds import build_63mul_hybrid_ir

# Wait: what if in prefix ops1 (before tau), the 32 - u read inputs are NOT just read >= 1 time above S,
# what if an input a_v > S read in ops1 had NO non-mul read in the ENTIRE program p.ops?!
# Wait: its 4 mul reads could be SOME in ops1 and SOME in ops2! If some of its mul reads are in ops2,
# then a_v IS STILL LIVE AT TAU (`a_v in liveQZ \ U_addrs`), so we ALREADY counted `a_v` in `liveTau` (`once in ops2`),
# AND if `a_v` is NOT live at tau (`a_v not in liveTau`), ALL its reads in `p.ops` happened in `ops1` (`>= 4` mul reads in `ops1` OR `>= 1` non-mul read in `ops1`)!!
# WHOA!! WAIT A SECOND!! CHECK THAT MATHEMATICAL STATEMENT!!
# Take ANY input `v not in U_tau` (`32 - u` such inputs, at distinct positive addresses `a_v`):
# Case 1: `a_v not in liveTau` (so `a_v` is DEAD at `tau`, OR overwritten in `ops2` before any read in `ops2` and not an untouched output!).
#   Wait: if `a_v not in liveTau`, then `ops2` NEVER reads the `tau`-value of `a_v`!
#   Wait: if `a_v` was NEVER read by a non-mul `isQZero` instruction in `ops1`, THEN at `tau`, `memTau[a_v]` STILL holds `[([v], 1)]` AND `invU v a_v memTau` holds (`ONLY cell a_v has lOfPoly v = true`!) — UNLESS `a_v` was overwritten by `.mul` in `ops1`!
#   Wait: if `a_v` WAS overwritten by `.mul` in `ops1` (with `0` non-mul reads in `ops1`), then `lOfPoly` of `v` vanished from ALL of `memTau`, so in `ops2` NO `.mul` can EVER create a new `v`-wedge! Thus ALL `>= 4` essential `.mul` wedges involving `v` MUST HAVE BEEN CREATED IN `ops1` BEFORE `a_v` WAS OVERWRITTEN, which means `a_v` had `>= 4` `.mul` reads IN `ops1`!!
#   AND if `a_v` was NOT overwritten in `ops1` AND `a_v not in liveTau`, then when we scrub `a_v` at `tau` (`masked simulation on liveTau`!), `v` vanishes from `memTau_masked` (`except in wedges already formed in ops1`!), so AGAIN ALL `>= 4` wedges involving `v` MUST HAVE BEEN FORMED IN `ops1`, meaning `a_v` had `>= 4` `.mul` reads IN `ops1`!!
# Case 2: `a_v in liveTau`!
#   Wait: `a_v` is STILL read `>= 1` time in `ops1` (since `v not in U_tau`, `a_v in allSrcs ops1`!), AND `a_v in liveTau`!
#   Does `a_v in liveTau` mean `4 * nonMul(ops1) + mul(ops1) >= 4`? NO, `a_v` could be read 1 time by `.mul` in `ops1` and 3 times by `.mul` in `ops2` (`so ops1 only has 1 mul read of a_v, while ops2 has 3 mul reads of a_v, and liveTau only counts 1 read in ops2`).
#   HOWEVER, look! If `a_v` has `0` non-mul reads in `ops1` AND `< 4` `.mul` reads in `ops1`, say `c in {1, 2, 3}` `.mul` reads in `ops1`, THEN `ops1` produced AT MOST `c` wedges involving `v`, SO `ops2` MUST PRODUCE AT LEAST `4 - c` NEW WEDGES INVOLVING `v` (`so a_v must either have >= 1 non-mul read in ops2 OR >= 4 - c mul reads in ops2`!!)!
#   WAIT A SECOND!! SUM OVER `ops1` AND `ops2`: THAT JUST RECOVERS `4 * N_S + M_S >= 4 * (32 - S)` GLOBALLY!

# WAIT — WHAT ABOUT `3 * N_S(ops1) + M_S(ops1) + 3 * (R_S(ops2) + Exit_S)`?!
# Let's test! For `v not in U_tau` with `a_v > S`:
# - Either `nonMul_ops1(a_v) >= 1`: contributes `3` to `3 * N_S(ops1)`!
# - Or `nonMul_ops1(a_v) == 0`:
#   * Subcase A: `mul_ops1(a_v) >= 3`: contributes `>= 3` to `M_S(ops1)`!
#   * Subcase B: `mul_ops1(a_v) == 2`: `ops1` made `<= 2` wedges with `v`, so `ops2` MUST read `a_v` (`a_v in readBeforeWrite ops2`) AT LEAST TWICE by `.mul` OR ONCE by `nonMul`!
#     Wait: if `ops2` reads `a_v` once by `nonMul`, `a_v` was ALREADY counted `1` in `liveTau`, so `2` in `M_S(ops1)` + `3 * 1` in `3 * liveTau`? No, `liveTau` ALREADY had `a_v` if `a_v` is part of `K_infty`... WAIT: IS `v` IN `kf(U_tau)` OR OUTSIDE `kf(U_tau)`?!
#   AHA!! LOOK AT `v not in U_tau`:
#   In `Milestone 1` (`m = 1, u = 1`, say `U_tau = {A_{0,0}}`):
#   ONLY `4` variables (`B_{0,0}, B_{0,1}, B_{0,2}, B_{0,3}`) are in `kf(U_tau)`!
#   The OTHER `31 - 4 = 27` read inputs `v not in U_tau U kf(U_tau)` (`and when p_clean = 3, say panels k=1,2,3`: if `a_v` is live at `tau` in `liveQZ`, DOES `a_v` INCREASE `|liveTau|` ABOVE `21`?!)
#   YES!! Look at Rank-Nullity on `liveRest`:
#   `|liveRest| = dim(ker(q_bar)) + dim(im(q_bar)) >= k + mfpq_clean(k_clean)`!
#   WAIT A SECOND!!
#   Look at `dim(C_clean / Lambda^2(K_infty))` when `p_clean = 3` (`3 clean panels, 24 clean variables`):
#   If `k = dim(K_infty)` increases from `4` (`just kf(U_tau)`) to `4 + d` (`because d extra inputs from clean panels are still live in K_infty at tau`!):
#   As long as `d <= 7` (` fewer than 8 clean-panel vectors in K_infty`), **`dim(C_clean / Lambda^2(K_infty))` IS STILL `16`!!** (Wait: can 1 clean panel = 8 vectors span ANY output `cOut i j`?! NO!! Every `cOut i j` is a sum over ALL FOUR panels `k = 0, 1, 2, 3`, so restricted to the 3 clean panels `k = 1, 2, 3`, EVERY nonzero output combination STILL has `ImDim >= 2 * 3 = 6` on EACH of the 3 clean panels, i.e., `ImDim >= 6 * ...` wait: on 3 clean panels, `cOut i j` has rank 3 (`6` variables: `A_{i,1}, B_{1,j}, A_{i,2}, B_{2,j}, A_{i,3}, B_{3,j}`), and ANY linear combination of `cOut` of matrix rank `rk` has `ImDim = 6 * rk` on the 3 clean panels!!)
#   WAIT A SECOND!! CHECK THAT!!
#   Let's check in Python what `min_{K <= V \ U} (|K| + dim(C / Lambda^2(K + U)))` ACTUALLY IS, AND MORE IMPORTANTLY, let's check what `3*N_4 + M_4 + ...` or multi-cut gives on the LP!

tiers = [0, 1, 4, 9, 16, 25]
# Wait: what if we ALSO check if ANY clean linear combination of ALREADY PROVED + Cutwidth gives > 374?
# In check_extra_gain.py, Milestone 2 gave 374. Why? Let's check dual variables (shadow prices) of the LP at 374!
from scipy.optimize import linprog
vnames = [f"{p}_{S}" for S in tiers for p in ["N", "M", "LQ", "HQ", "Exit"]]
nV = len(vnames); idx = {nm: i for i, nm in enumerate(vnames)}
rows, ubs = [], []; rnames = []
def ge(d, rhs, nm):
    r = np.zeros(nV)
    for k, v in d.items(): r[idx[k]] = -float(v)
    rows.append(r); ubs.append(-float(rhs)); rnames.append(nm)

for i_s in range(len(tiers) - 1):
    S1, S2 = tiers[i_s], tiers[i_s + 1]
    for p in ["N", "M", "LQ", "HQ", "Exit"]:
        ge({f"{p}_{S1}": 1, f"{p}_{S2}": -1}, 0, f"mono_{p}_{S1}_{S2}")
for S in tiers:
    ge({f"Exit_{S}": 1}, max(0, 16 - S), f"Exit_{S}")
    ge({f"N_{S}": 1, f"M_{S}": 1}, max(0, 32 - S), f"QZ_{S}")
    ge({f"N_{S}": 4, f"M_{S}": 1}, 4 * max(0, 32 - S), f"4Use_{S}")
ge({"M_0": 1}, 60, "M0>=60"); ge({"M_1": 1}, 30, "M1>=30")
ge({"LQ_0": 1}, 30, "LQ0>=30"); ge({"HQ_0": 1}, 32, "HQ0>=32")
ge({"LQ_1": 1, "HQ_1": 1}, 31, "QNZ1>=31")
ge({"N_1":1,"M_1":1,"LQ_1":1,"HQ_1":1,"Exit_1":1}, 57, "R1>=57")
ge({"N_4":1,"M_4":1,"LQ_4":1,"HQ_4":1,"Exit_4":1}, 48, "R4>=48")
ge({"N_9":1,"M_9":1,"LQ_9":1,"HQ_9":1,"Exit_9":1}, 34, "R9>=34")
ge({"N_16":1,"M_16":1,"LQ_16":1,"HQ_16":1,"Exit_16":1}, 20, "R16>=20")

res = linprog(c=np.ones(nV), A_ub=np.array(rows), b_ub=np.array(ubs), bounds=(0, None), method="highs")
print(f"LP relaxation = {res.fun:.4f}")
for nm, dual in zip(rnames, -res.ineqlin.marginals):
    if dual > 1e-6:
        print(f"  active dual: {nm:20s} weight = {dual:.4f}")
