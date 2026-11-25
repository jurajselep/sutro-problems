"""Step 3d Probe: Measure exact address-coloring Dally cost of non-classical
4x4 matmul circuits (1-level Winograd-Strassen 56-mul, 2-level 49-mul,
and Winograd 48-mul inner product) vs classical 64-mul."""
from __future__ import annotations

import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, ROOT)

import matmul  # noqa: E402
from matmul.submissions.hkkk_ilp_4x4 import emit_ir, solve_assignment  # noqa: E402


def build_winograd_48_trace():
    """Winograd (1968) 48-mul quadratic algorithm over Z (no division by 2!):
    alpha[i] = A[i,0]*A[i,1] + A[i,2]*A[i,3]  (8 muls, 4 adds)
    beta[j]  = B[1,j]*B[0,j] + B[3,j]*B[2,j]  (8 muls, 4 adds)
    C[i,j]   = (A[i,0]+B[1,j])*(A[i,1]+B[0,j]) + (A[i,2]+B[3,j])*(A[i,3]+B[2,j]) - alpha[i] - beta[j]
    """
    ops = []
    for i in range(4):
        ops.append(("mul", f"al0_{i}", [f"A_{i}_0", f"A_{i}_1"]))
        ops.append(("mul", f"al1_{i}", [f"A_{i}_2", f"A_{i}_3"]))
        ops.append(("add", f"al_{i}", [f"al0_{i}", f"al1_{i}"]))
    for j in range(4):
        ops.append(("mul", f"be0_{j}", [f"B_1_{j}", f"B_0_{j}"]))
        ops.append(("mul", f"be1_{j}", [f"B_3_{j}", f"B_2_{j}"]))
        ops.append(("add", f"be_{j}", [f"be0_{j}", f"be1_{j}"]))
    for i in range(4):
        for j in range(4):
            ops.append(("add", f"u0_{i}_{j}", [f"A_{i}_0", f"B_1_{j}"]))
            ops.append(("add", f"v0_{i}_{j}", [f"A_{i}_1", f"B_0_{j}"]))
            ops.append(("mul", f"m0_{i}_{j}", [f"u0_{i}_{j}", f"v0_{i}_{j}"]))
            ops.append(("add", f"u1_{i}_{j}", [f"A_{i}_2", f"B_3_{j}"]))
            ops.append(("add", f"v1_{i}_{j}", [f"A_{i}_3", f"B_2_{j}"]))
            ops.append(("mul", f"m1_{i}_{j}", [f"u1_{i}_{j}", f"v1_{i}_{j}"]))
            ops.append(("add", f"s0_{i}_{j}", [f"m0_{i}_{j}", f"m1_{i}_{j}"]))
            ops.append(("sub", f"s1_{i}_{j}", [f"s0_{i}_{j}", f"al_{i}"]))
            ops.append(("sub", f"O_{i}_{j}", [f"s1_{i}_{j}", f"be_{j}"]))
    return ops


def build_strassen_1level_56mul_trace():
    """1-level Winograd-Strassen on 2x2 blocks of 2x2 matrices, with classical 2x2 leaves (56 muls, 88 adds/subs)."""
    ops = []

    def blk_a(bi, bk):
        return [[f"A_{2*bi+r}_{2*bk+c}" for c in range(2)] for r in range(2)]

    def blk_b(bk, bj):
        return [[f"B_{2*bk+r}_{2*bj+c}" for c in range(2)] for r in range(2)]

    def mat_op(opc, name, X, Y):
        out = [[f"{name}_{r}_{c}" for c in range(2)] for r in range(2)]
        for r in range(2):
            for c in range(2):
                ops.append((opc, out[r][c], [X[r][c], Y[r][c]]))
        return out

    def mat_mul2(name, X, Y):
        out = [[f"{name}_{r}_{c}" for c in range(2)] for r in range(2)]
        for r in range(2):
            for c in range(2):
                p0 = f"{name}_p0_{r}_{c}"
                p1 = f"{name}_p1_{r}_{c}"
                ops.append(("mul", p0, [X[r][0], Y[0][c]]))
                ops.append(("mul", p1, [X[r][1], Y[1][c]]))
                ops.append(("add", out[r][c], [p0, p1]))
        return out

    A11, A12, A21, A22 = blk_a(0, 0), blk_a(0, 1), blk_a(1, 0), blk_a(1, 1)
    B11, B12, B21, B22 = blk_b(0, 0), blk_b(0, 1), blk_b(1, 0), blk_b(1, 1)

    # Winograd's 15-addition variant of 2x2 Strassen:
    S1 = mat_op("add", "S1", A21, A22)
    S2 = mat_op("sub", "S2", S1, A11)
    S3 = mat_op("sub", "S3", A11, A21)
    S4 = mat_op("sub", "S4", A12, S2)

    T1 = mat_op("sub", "T1", B12, B11)
    T2 = mat_op("sub", "T2", B22, T1)
    T3 = mat_op("sub", "T3", B22, B12)
    T4 = mat_op("sub", "T4", T2, B21)

    M1 = mat_mul2("M1", A11, B11)
    M2 = mat_mul2("M2", A12, B21)
    M3 = mat_mul2("M3", S4, B22)
    M4 = mat_mul2("M4", A22, T4)
    M5 = mat_mul2("M5", S1, T1)
    M6 = mat_mul2("M6", S2, T2)
    M7 = mat_mul2("M7", S3, T3)

    U1 = mat_op("add", "U1", M1, M2)
    U2 = mat_op("add", "U2", M1, M6)
    U3 = mat_op("add", "U3", U2, M7)
    U4 = mat_op("add", "U4", U2, M5)
    U5 = mat_op("add", "U5", U4, M3)
    U6 = mat_op("sub", "U6", U3, M4)
    U7 = mat_op("add", "U7", U3, M5)

    # Map U1->C11, U5->C12, U6->C21, U7->C22 by renaming those 16 outputs to O_i_j
    rename = {}
    for r in range(2):
        for c in range(2):
            rename[U1[r][c]] = f"O_{r}_{c}"
            rename[U5[r][c]] = f"O_{r}_{2+c}"
            rename[U6[r][c]] = f"O_{2+r}_{c}"
            rename[U7[r][c]] = f"O_{2+r}_{2+c}"
    final_ops = []
    for opc, o, ins in ops:
        final_ops.append((opc, rename.get(o, o), [rename.get(x, x) for x in ins]))
    return final_ops


def main():
    for name, fn in [
        ("Winograd 48-mul (quadratic)", build_winograd_48_trace),
        ("Winograd-Strassen 1-level 56-mul", build_strassen_1level_56mul_trace),
    ]:
        ops = fn()
        assign, obj = solve_assignment(ops, max_addr=64, time_limit=30.0)
        ir = emit_ir(ops, assign)
        verified = matmul.score_4x4(ir)
        n_mul = sum(1 for op, _, _ in ops if op == "mul")
        n_add = sum(1 for op, _, _ in ops if op in ("add", "sub"))
        print(f"{name:<34}: ops={len(ops)} (mul={n_mul}, add/sub={n_add}), exact_alloc_cost={verified}")


if __name__ == "__main__":
    main()
