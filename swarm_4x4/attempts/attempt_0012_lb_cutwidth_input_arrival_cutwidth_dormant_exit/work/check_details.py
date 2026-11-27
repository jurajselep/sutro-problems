import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from ortools.sat.python import cp_model

# 1. Check panel-only formula for u in {12, 13} at S=4 and S=1:
for u_sz in [1, 2, 12, 13]:
    # Enumerate over (uA_0..3, uB_0..3, drA_cnt, dcB_cnt)? No, exact CP-SAT to see tightest cases!
    model = cp_model.CpModel()
    u = [model.NewBoolVar(f"u_{i}") for i in range(32)]
    model.Add(sum(u) == u_sz)
    drA = [model.NewBoolVar(f"dr_{i}") for i in range(4)]
    dcB = [model.NewBoolVar(f"dc_{j}") for j in range(4)]
    for i in range(4): model.AddMaxEquality(drA[i], [u[4*i+k] for k in range(4)])
    for j in range(4): model.AddMaxEquality(dcB[j], [u[16+4*k+j] for k in range(4)])
    kA = [model.NewBoolVar(f"kA_{k}") for k in range(4)]
    kB = [model.NewBoolVar(f"kB_{k}") for k in range(4)]
    kd = [model.NewBoolVar(f"kd_{k}") for k in range(4)]
    for k in range(4):
        model.AddMaxEquality(kA[k], [u[4*i+k] for i in range(4)])
        model.AddMaxEquality(kB[k], [u[16+4*k+j] for j in range(4)])
        model.AddMaxEquality(kd[k], [kA[k], kB[k]])
    kf = []
    for k in range(4):
        for j in range(4):
            bf = model.NewBoolVar(f"kfB_{k}_{j}")
            model.AddBoolAnd([kA[k], u[16+4*k+j].Not()]).OnlyEnforceIf(bf)
            model.AddBoolOr([kA[k].Not(), u[16+4*k+j]]).OnlyEnforceIf(bf.Not())
            kf.append(bf)
        for i in range(4):
            af = model.NewBoolVar(f"kfA_{i}_{k}")
            model.AddBoolAnd([kB[k], u[4*i+k].Not()]).OnlyEnforceIf(af)
            model.AddBoolOr([kB[k].Not(), u[4*i+k]]).OnlyEnforceIf(af.Not())
            kf.append(af)
    pcl = model.NewIntVar(0, 4, "pcl"); model.Add(pcl == 4 - sum(kd))
    # WAIT: What if mfpq ONLY uses pcl >= 1 -> 8 and pcl >= 2 -> 16?!
    mfpq = model.NewIntVar(0, 16, "mfpq"); model.AddElement(pcl, [0, 8, 16, 16, 16], mfpq)
    Bp = model.NewIntVar(0, 64, "Bp"); model.Add(Bp == u_sz + sum(kf) + mfpq)
    cr = model.NewIntVar(0, 4, "cr"); cc = model.NewIntVar(0, 4, "cc")
    model.Add(cr == 4 - sum(drA)); model.Add(cc == 4 - sum(dcB))
    eo = model.NewIntVar(0, 16, "eo"); model.AddMultiplicationEquality(eo, [cr, cc])
    for S in [1, 4, 9, 16]:
        ms = model.Clone()
        pref = max(0, 32 - u_sz - S); ex = max(0, 16 - S)
        t1 = ms.NewIntVar(0, 64, "t1"); ms.AddMaxEquality(t1, [0, ms.GetIntVarFromProtoIndex(Bp.Index()) - S])
        t2 = ms.NewIntVar(0, 16, "t2"); ms.AddMaxEquality(t2, [0, ex - ms.GetIntVarFromProtoIndex(eo.Index())])
        ob = ms.NewIntVar(0, 100, "ob"); ms.Add(ob == pref + t1 + t2)
        ms.Minimize(ob); slv = cp_model.CpSolver(); slv.Solve(ms)
        if S == 4 or (u_sz <= 2 and S in [9, 16]):
            print(f"u={u_sz:2d}, S={S:2d}: min={int(slv.ObjectiveValue())} at Bp={slv.Value(ms.GetIntVarFromProtoIndex(Bp.Index()))}, pcl={slv.Value(ms.GetIntVarFromProtoIndex(pcl.Index()))}, eo={slv.Value(ms.GetIntVarFromProtoIndex(eo.Index()))}")

# 2. Check exact LB score from FourUse + Cutwidth bounds!
tiers = [0, 1, 4, 9, 16, 25]
def check_lb(r_bounds):
    # First check pure omega-friendly sum!
    # In FourUse.lean we have:
    # QZ_0 + QZ_1 + QZ_4 + QZ_9 + QZ_16 + QZ_25 >= 220
    # LowQ_0 >= 30, HighQ_0 >= 32 (so QNZ_0 >= 62)
    # QNZ_1 >= 31
    # Exit_0 >= 16, Exit_1 >= 15, Exit_4 >= 12, Exit_9 >= 7
    # Wait: in FourUse.lean:
    # (QZ_0+QZ_1+QZ_4+QZ_9+QZ_16+QZ_25) + (QNZ_0 + QNZ_1 + QNZ_4 + QNZ_9 + QNZ_16 + QNZ_25) + (Exit_0..25)
    # Wait! R_{>S} = opsReadsAbove S + exitReadsAbove S = QZ_S + QNZ_S + Exit_S!
    # Look! If we replace (QZ_4 + QNZ_4 + Exit_4) + (QZ_9 + QNZ_9 + Exit_9) + (QZ_16 + QNZ_16 + Exit_16)
    # WAIT A MINUTE! In FourUse.lean, QZ_4, QZ_9, QZ_16 WERE ALREADY PART OF `qZero_tiers_sum_ge_220`!!
    # Let's check what the EXACT LP/MILP minimum is with FourUse's exact constraints + r_bounds!
    vnames = [f"{p}_{S}" for S in tiers for p in ["N", "M", "LQ", "HQ", "Exit"]]
    nV = len(vnames); idx = {nm: i for i, nm in enumerate(vnames)}
    rows, ubs = [], []
    def ge(d, rhs):
        r = np.zeros(nV)
        for k, v in d.items(): r[idx[k]] = -float(v)
        rows.append(r); ubs.append(-float(rhs))
    # Only include constraints ACTUALLY PROVED in FourUse.lean + r_bounds:
    ge({"N_0": 1, "N_4": -1}, 0)
    ge({"N_1": 1, "N_4": -1}, 0)
    ge({"M_0": 1}, 60)
    ge({"M_1": 1}, 30)
    ge({"N_4": 4, "M_4": 1}, 112)
    ge({"N_9": 1, "M_9": 1}, 23)
    ge({"N_16": 1, "M_16": 1}, 16)
    ge({"N_25": 1, "M_25": 1}, 7)
    ge({"LQ_0": 1}, 30)
    ge({"HQ_0": 1}, 32)
    ge({"LQ_1": 1, "HQ_1": 1}, 31)
    ge({"Exit_0": 1}, 16)
    ge({"Exit_1": 1}, 15)
    ge({"Exit_4": 1}, 12)
    ge({"Exit_9": 1}, 7)
    for S, rhs in r_bounds.items():
        ge({f"N_{S}": 1, f"M_{S}": 1, f"LQ_{S}": 1, f"HQ_{S}": 1, f"Exit_{S}": 1}, rhs)
    res = milp(c=np.ones(nV), integrality=np.ones(nV), bounds=Bounds(0, np.inf),
               constraints=LinearConstraint(np.array(rows), -np.inf, np.array(ubs)))
    return int(round(res.fun)), {vnames[i]: int(round(res.x[i])) for i in range(nV) if res.x[i] > 0.5}

print("\n=== LB SCORE WITH FOURUSE + R_BOUNDS ===")
for name, rb in [
    ("Baseline FourUse", {}),
    ("Milestone 1 (4:44, 9:34, 16:20)", {4: 44, 9: 34, 16: 20}),
    ("m=2 only (4:48? wait u=3?, 9:34, 16:20)", {4: 44, 9: 34, 16: 20}),
    ("Milestone 2 Panel-only (1:57, 4:48, 9:34, 16:20)", {1: 57, 4: 48, 9: 34, 16: 20}),
]:
    sc, sol = check_lb(rb)
    print(f"  {name:50s} -> LB = {sc} : {sol}")
