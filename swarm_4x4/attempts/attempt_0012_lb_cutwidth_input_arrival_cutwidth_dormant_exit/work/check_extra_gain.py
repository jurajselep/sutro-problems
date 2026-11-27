import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

tiers = [0, 1, 4, 9, 16, 25]

def test_lp(extra_constraints_fn=None, label=""):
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
    ge({"LQ_1": 1, "HQ_1": 1}, 31)
    ge({"LQ_1": 2, "HQ_1": 2, "LQ_0": -1, "HQ_0": -1}, 0)

    if extra_constraints_fn:
        extra_constraints_fn(ge)

    res = milp(c=np.ones(nV), integrality=np.ones(nV), bounds=Bounds(0, np.inf),
               constraints=LinearConstraint(np.array(rows), -np.inf, np.array(ubs)))
    sol = {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}
    print(f"{label:55s} -> LB = {int(round(res.fun))}")
    for S in tiers:
        rS = sum(sol.get(f"{p}_{S}", 0) for p in ["N", "M", "LQ", "HQ", "Exit"])
        print(f"   S={S:2d}: N={sol.get(f'N_{S}',0):2d}, M={sol.get(f'M_{S}',0):2d}, LQ={sol.get(f'LQ_{S}',0):2d}, HQ={sol.get(f'HQ_{S}',0):2d}, Ex={sol.get(f'Exit_{S}',0):2d}  (R={rS:3d})")

test_lp(None, "0. Baseline + all S in 4*N_S+M_S")
test_lp(lambda ge: (
    ge({"N_4":1,"M_4":1,"LQ_4":1,"HQ_4":1,"Exit_4":1}, 44),
    ge({"N_9":1,"M_9":1,"LQ_9":1,"HQ_9":1,"Exit_9":1}, 34),
    ge({"N_16":1,"M_16":1,"LQ_16":1,"HQ_16":1,"Exit_16":1}, 20),
), "1. Milestone 1 (R4>=44, R9>=34, R16>=20)")
test_lp(lambda ge: (
    ge({"N_1":1,"M_1":1,"LQ_1":1,"HQ_1":1,"Exit_1":1}, 57),
    ge({"N_4":1,"M_4":1,"LQ_4":1,"HQ_4":1,"Exit_4":1}, 48),
    ge({"N_9":1,"M_9":1,"LQ_9":1,"HQ_9":1,"Exit_9":1}, 34),
    ge({"N_16":1,"M_16":1,"LQ_16":1,"HQ_16":1,"Exit_16":1}, 20),
), "2. Milestone 2 (R1>=57, R4>=48, R9>=34, R16>=20)")
