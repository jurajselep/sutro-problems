import sys
sys.path.insert(0, "/home/mnau/.gemini/antigravity-cli/brain/cf3f630e-a3ca-418a-b077-6f05a702b8bc/scratch")
from finalize_wave4_bounds import run_exact_multicut_with_forced_neighbors
from check_final_3sec import check_subspace_cap_improvement
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from ortools.sat.python import cp_model

b1, bm = run_exact_multicut_with_forced_neighbors()
check_subspace_cap_improvement()

# Let's check ALL m in 1..30 with Panel-only vs Panel+CleanRC, and see exact tier bounds and total LB!
def full_1cut_scan():
    tbl_rc = []
    for r_c in range(5):
        for c_c in range(5):
            for ks in range(33):
                hi = max(ks, 4 * (r_c + c_c))
                best_k = min(
                    k_s + max(0, r_c * c_c - ((k_s // 4) ** 2) // 4)
                    for k_s in range(ks, hi + 1)
                )
                tbl_rc.append(best_k)

    res_panel = {S: [0]*33 for S in [0, 1, 4, 9, 16, 25]}
    res_both  = {S: [0]*33 for S in [0, 1, 4, 9, 16, 25]}
    B_panel_min = [0]*33
    B_both_min  = [0]*33

    for u_sz in range(1, 32):
        model = cp_model.CpModel()
        u = [model.NewBoolVar(f"u_{i}") for i in range(32)]
        model.Add(sum(u) == u_sz)
        drA, dcB = [], []
        for i in range(4):
            b = model.NewBoolVar(f"dr_{i}"); model.AddMaxEquality(b, [u[4*i+k] for k in range(4)]); drA.append(b)
        for j in range(4):
            b = model.NewBoolVar(f"dc_{j}"); model.AddMaxEquality(b, [u[16+4*k+j] for k in range(4)]); dcB.append(b)
        kA = [model.NewBoolVar(f"kA_{k}") for k in range(4)]
        kB = [model.NewBoolVar(f"kB_{k}") for k in range(4)]
        kd = [model.NewBoolVar(f"kd_{k}") for k in range(4)]
        for k in range(4):
            model.AddMaxEquality(kA[k], [u[4*i+k] for i in range(4)])
            model.AddMaxEquality(kB[k], [u[16+4*k+j] for j in range(4)])
            model.AddMaxEquality(kd[k], [kA[k], kB[k]])
        kf_all, kf_rest, kf_sub = [], [], []
        for k in range(4):
            for j in range(4):
                bf = model.NewBoolVar(f"kfB_{k}_{j}")
                model.AddBoolAnd([kA[k], u[16+4*k+j].Not()]).OnlyEnforceIf(bf)
                model.AddBoolOr([kA[k].Not(), u[16+4*k+j]]).OnlyEnforceIf(bf.Not())
                kf_all.append(bf)
                b_rest = model.NewBoolVar(f"brB_{k}_{j}")
                model.AddBoolAnd([bf, dcB[j]]).OnlyEnforceIf(b_rest)
                model.AddBoolOr([bf.Not(), dcB[j].Not()]).OnlyEnforceIf(b_rest.Not())
                kf_rest.append(b_rest)
                b_sub = model.NewBoolVar(f"bsB_{k}_{j}")
                model.AddBoolAnd([bf, dcB[j].Not()]).OnlyEnforceIf(b_sub)
                model.AddBoolOr([bf.Not(), dcB[j]]).OnlyEnforceIf(b_sub.Not())
                kf_sub.append(b_sub)
            for i in range(4):
                af = model.NewBoolVar(f"kfA_{i}_{k}")
                model.AddBoolAnd([kB[k], u[4*i+k].Not()]).OnlyEnforceIf(af)
                model.AddBoolOr([kB[k].Not(), u[4*i+k]]).OnlyEnforceIf(af.Not())
                kf_all.append(af)
                a_rest = model.NewBoolVar(f"arA_{i}_{k}")
                model.AddBoolAnd([af, drA[i]]).OnlyEnforceIf(a_rest)
                model.AddBoolOr([af.Not(), drA[i].Not()]).OnlyEnforceIf(a_rest.Not())
                kf_rest.append(a_rest)
                a_sub = model.NewBoolVar(f"asA_{i}_{k}")
                model.AddBoolAnd([af, drA[i].Not()]).OnlyEnforceIf(a_sub)
                model.AddBoolOr([af.Not(), drA[i]]).OnlyEnforceIf(a_sub.Not())
                kf_sub.append(a_sub)

        pcl = model.NewIntVar(0, 4, "pcl"); model.Add(pcl == 4 - sum(kd))
        mfpq = model.NewIntVar(0, 16, "mfpq"); model.AddElement(pcl, [0, 8, 16, 16, 16], mfpq)
        Bp = model.NewIntVar(0, 64, "Bp"); model.Add(Bp == u_sz + sum(kf_all) + mfpq)

        cr = model.NewIntVar(0, 4, "cr"); cc = model.NewIntVar(0, 4, "cc")
        model.Add(cr == 4 - sum(drA)); model.Add(cc == 4 - sum(dcB))
        eo = model.NewIntVar(0, 16, "eo"); model.AddMultiplicationEquality(eo, [cr, cc])
        kfs_v = model.NewIntVar(0, 32, "kfsv"); model.Add(kfs_v == sum(kf_sub))
        idx_rc = model.NewIntVar(0, len(tbl_rc) - 1, "idx_rc")
        model.Add(idx_rc == cr * 165 + cc * 33 + kfs_v)
        rc_term = model.NewIntVar(0, 64, "rc_term")
        model.AddElement(idx_rc, tbl_rc, rc_term)
        Brc = model.NewIntVar(0, 64, "Brc"); model.Add(Brc == u_sz + sum(kf_rest) + rc_term)
        Bboth = model.NewIntVar(0, 64, "Bboth"); model.AddMaxEquality(Bboth, [Bp, Brc])

        slv = cp_model.CpSolver()
        mp = model.Clone(); mp.Minimize(mp.GetIntVarFromProtoIndex(Bp.Index())); slv.Solve(mp)
        B_panel_min[u_sz] = int(slv.ObjectiveValue())
        mb = model.Clone(); mb.Minimize(mb.GetIntVarFromProtoIndex(Bboth.Index())); slv.Solve(mb)
        B_both_min[u_sz] = int(slv.ObjectiveValue())

        for S in [0, 1, 4, 9, 16, 25]:
            for tag, Bv, out_d in [("p", Bp, res_panel), ("b", Bboth, res_both)]:
                ms = model.Clone()
                pref = max(0, 32 - u_sz - S); ex = max(0, 16 - S)
                t1 = ms.NewIntVar(0, 64, "t1"); ms.AddMaxEquality(t1, [0, ms.GetIntVarFromProtoIndex(Bv.Index()) - S])
                t2 = ms.NewIntVar(0, 16, "t2"); ms.AddMaxEquality(t2, [0, ex - ms.GetIntVarFromProtoIndex(eo.Index())])
                ob = ms.NewIntVar(0, 100, "ob"); ms.Add(ob == pref + t1 + t2)
                ms.Minimize(ob); slv.Solve(ms)
                out_d[S][u_sz] = int(slv.ObjectiveValue())

    print("\n=== FULL 1-CUT SCAN (worst case over u in {m, m+1}) ===")
    for S in [0, 1, 4, 9, 16, 25]:
        bp = max((min(res_panel[S][m], res_panel[S][m+1]), m) for m in range(1, 31))
        bb = max((min(res_both[S][m], res_both[S][m+1]), m) for m in range(1, 31))
        print(f"  S={S:2d}: Panel-only best = {bp[0]:2d} (at m={bp[1]:2d}, m=1 gives {min(res_panel[S][1], res_panel[S][2]):2d}) | Panel+RC best = {bb[0]:2d} (at m={bb[1]:2d})")

full_1cut_scan()
