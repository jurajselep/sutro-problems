"""Verify exact Loomis-Whitney segment inequalities across all G-splits & tiers on all 13 circuits + LP!"""
from __future__ import annotations
import contextlib, io, itertools, os, sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

ROOT = "/home/mnau/Projects/sutro-problems"
SCRATCH = "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch"
sys.path.insert(0, ROOT)
sys.path.insert(0, SCRATCH)

import testbed as tb
from final_synthesis_milp import load_all_12_circuits
from finalize_wave4_bounds import build_63mul_hybrid_ir

def min_dim_lw(c: int) -> int:
    if c <= 0: return 0
    if c == 1: return 8
    if c == 2: return 12
    if c <= 4: return 16
    if c <= 6: return 20
    if c <= 9: return 24
    if c <= 12: return 28
    return 32

def seg_w_lb(S: int, c: int, Q_seg: int, first_seg: bool, frozen_in_S: int = 0) -> int:
    S_eff = max(0, S - frozen_in_S)
    if first_seg:
        # H = 0 in seg 1 (initMem has qOfPoly = qZero everywhere, and any QNZ read in seg 1 was written in seg 1!)
        return max(0, min_dim_lw(c) - S_eff)
    H_max = S_eff + Q_seg
    return min(
        max(0, min_dim_lw(c - q_eff) + q_eff - S_eff - Q_seg)
        for q_eff in range(0, H_max + 1)
    )

# Check all 2-segment, 3-segment, and 4-segment partitions at S=1, 4, 9!
# Recall for G segments (G <= 4):
#   (4 - G) * N_S + (N_S + M_S) >= sum_{g=1}^G W_g + (4 - G) * (32 - S)
# i.e. (5 - G) * N_S + M_S + alpha * QNZ_S >= min_{Q_1+...+Q_G = Q} (sum_g W_g(Q_g) + alpha * Q) + (4 - G)*(32 - S)!
# Wait: what if Exit_S = 16 - S + ex_extra? After `done` outputs finalized, at least `max(0, done - Exit_S)` are in `1..S`!
# Even WITHOUT frozen_in_S (`frozen_in_S = 0`), let's compute the exact RHS for every partition of 16 into G=2,3,4 parts!

best_ineqs = []
for S in [1, 4, 9]:
    for G in [2, 3, 4]:
        # Generate compositions of 16 into G positive parts:
        for parts in itertools.product(range(1, 16), repeat=G):
            if sum(parts) != 16:
                continue
            for alpha in range(0, 8):
                # Find min over all Q_total in 0..20 and compositions Q_2 + ... + Q_G <= Q_total:
                # Note seg 1 needs ZERO Q_1 (`Q_1 >= 0` is unused, so adversary puts all Q into Q_2..Q_G)!
                w1 = seg_w_lb(S, parts[0], 0, True)
                # DP over segments 2..G for total Q in 0..24:
                dp = [w1 + alpha * q for q in range(25)]  # wait: alpha * q_seg per segment
                dp = [0] * 25
                for g_idx in range(1, G):
                    c_g = parts[g_idx]
                    new_dp = [9999] * 25
                    for q_prev in range(25):
                        for q_g in range(25 - q_prev):
                            val = dp[q_prev] + seg_w_lb(S, c_g, q_g, False) + alpha * q_g
                            if val < new_dp[q_prev + q_g]:
                                new_dp[q_prev + q_g] = val
                    dp = new_dp
                # Note for Q >= 24, W_g >= 0 and alpha * Q grows if alpha >= 1 (for alpha == 0, check Q=24 where all W_g=0):
                rhs = w1 + min(dp) + (4 - G) * max(0, 32 - S)
                best_ineqs.append((S, G, alpha, rhs, parts))

# Deduplicate to keep max rhs for each (S, G, alpha):
top_map = {}
for S, G, alpha, rhs, parts in best_ineqs:
    key = (S, G, alpha)
    if key not in top_map or rhs > top_map[key][0]:
        top_map[key] = (rhs, parts)

print("=== EXACT BEST LOOMIS-WHITNEY SEGMENT INEQUALITIES: `(5-G)*N_S + M_S + alpha*QNZ_S >= RHS` ===")
for (S, G, alpha), (rhs, parts) in sorted(top_map.items()):
    if alpha in [0, 1, 2, 3, 4, 5, 6]:
        print(f"  S={S:2d}, G={G}, alpha={alpha}:  {5-G}*N_{S} + M_{S} + {alpha}*QNZ_{S} >= {rhs:3d}   (via parts={parts})")

# Verify ALL of them on all 13 circuits!
circuits = load_all_12_circuits()
circuits["Hybrid_63mul_1block"] = build_63mul_hybrid_ir()
for nm, ir in circuits.items():
    with contextlib.redirect_stdout(io.StringIO()):
        r = tb.analyze_ir(nm, ir)
    N, M, Q = r["N"], r["M"], r["QNZ"]
    for (S, G, alpha), (rhs, parts) in top_map.items():
        lhs = (5 - G) * N[S] + M[S] + alpha * Q[S]
        assert lhs >= rhs, f"VIOLATION on {nm} for {(S,G,alpha,parts)}: {lhs} < {rhs}!"
print("100% ZERO VIOLATIONS ACROSS ALL 13 CIRCUITS FOR ALL (S, G, alpha) INEQUALITIES!")

# Solve exact MILP with ALL Loomis-Whitney segment inequalities (and check frozen_in_S too!):
tiers = [0, 1, 4, 9, 16, 25]
vnames = [f"{p}_{S}" for S in tiers for p in ["N", "M", "LQ", "HQ", "Exit"]]
nV = len(vnames); idx = {nm: i for i, nm in enumerate(vnames)}
rows, ubs = [], []
def ge(d, rhs):
    r = np.zeros(nV)
    for k, v in d.items(): r[idx[k]] = -float(v)
    rows.append(r); ubs.append(-float(rhs))

for i_s in range(len(tiers) - 1):
    S1, S2 = tiers[i_s], tiers[i_s + 1]
    for p in ["N", "M", "LQ", "HQ", "Exit"]:
        ge({f"{p}_{S1}": 1, f"{p}_{S2}": -1}, 0)
for S in tiers:
    ge({f"Exit_{S}": 1}, max(0, 16 - S))
    ge({f"N_{S}": 1, f"M_{S}": 1}, max(0, 32 - S))
    ge({f"N_{S}": 4, f"M_{S}": 1}, 4 * max(0, 32 - S))
ge({"M_0": 1}, 60); ge({"M_1": 1}, 30)
ge({"LQ_0": 1}, 30); ge({"HQ_0": 1}, 32)
ge({"LQ_1": 2, "HQ_1": 2, "LQ_0": -1, "HQ_0": -1}, 0)

for (S, G, alpha), (rhs, parts) in top_map.items():
    ge({f"N_{S}": 5 - G, f"M_{S}": 1, f"LQ_{S}": alpha, f"HQ_{S}": alpha}, rhs)

res = milp(c=np.ones(nV), integrality=np.ones(nV), bounds=Bounds(0, np.inf),
           constraints=LinearConstraint(np.array(rows), -np.inf, np.array(ubs)))
print(f"\nEXACT MILP SCORE WITH ALL G=2,3,4 LOOMIS-WHITNEY INEQUALITIES: LB = {int(round(res.fun))} (+{int(round(res.fun))-363})")
sol = {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}
print("Minimizer:", sol)
