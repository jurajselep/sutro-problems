import Matmul4x4.Proofs.AffineCertificate
namespace Matmul4x4.Proofs.FamilyAffineRows
open Matmul4x4.Proofs.AffineCertificate
def familyValues (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int) : List Int := [c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, d, dd, g, vertices]
def a0 : Row := ((-31), [1, 0, 1])
theorem a0_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n1-31) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a0 := by
  simp only [eval, dot, familyValues, a0, List.headD, List.tail]
  omega
def a1 : Row := ((-13), [0, 0, 0, 0, 0, 1, 0, 0, 0, 1])
theorem a1_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ q4+e4-13) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a1 := by
  simp only [eval, dot, familyValues, a1, List.headD, List.tail]
  omega
def a2 : Row := ((-32), [0, -1, 0, 0, 0, 0, 1, -3, 0, 0, 0, -1])
theorem a2_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -n0+t0-3*p-d-32) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a2 := by
  simp only [eval, dot, familyValues, a2, List.headD, List.tail]
  omega
def a3 : Row := ((-32), [0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, -2])
theorem a3_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -p+2*q1-2*d-32) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a3 := by
  simp only [eval, dot, familyValues, a3, List.headD, List.tail]
  omega
def a4 : Row := (387, [0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1])
theorem a4_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a4 := by
  simp only [eval, dot, familyValues, a4, List.headD, List.tail]
  omega
def a5 : Row := (0, [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4])
theorem a5_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -c+4*g) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a5 := by
  simp only [eval, dot, familyValues, a5, List.headD, List.tail]
  omega
def a6 : Row := (0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
theorem a6_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ d) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a6 := by
  simp only [eval, dot, familyValues, a6, List.headD, List.tail]
  omega
def a7 : Row := ((-120), [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1])
theorem a7_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -c+dd-g-120) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a7 := by
  simp only [eval, dot, familyValues, a7, List.headD, List.tail]
  omega
def a8 : Row := ((-76), [3, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2, -2])
theorem a8_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a8 := by
  simp only [eval, dot, familyValues, a8, List.headD, List.tail]
  omega
def a9 : Row := ((-43), [0, 0, 0, 1, 1])
theorem a9_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n4+m4-43) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a9 := by
  simp only [eval, dot, familyValues, a9, List.headD, List.tail]
  omega
def a10 : Row := ((-40), [0, 0, 0, 0, 0, 0, 0, 1])
theorem a10_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ p-40) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a10 := by
  simp only [eval, dot, familyValues, a10, List.headD, List.tail]
  omega
def a11 : Row := ((-152), [-3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -1])
theorem a11_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -3*c+4*p-g-152) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a11 := by
  simp only [eval, dot, familyValues, a11, List.headD, List.tail]
  omega
def a12 : Row := (10, [1, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1, 2, -2])
theorem a12_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a12 := by
  simp only [eval, dot, familyValues, a12, List.headD, List.tail]
  omega
def a13 : Row := ((-485), [-5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4])
theorem a13_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -5*c+4*dd-485) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a13 := by
  simp only [eval, dot, familyValues, a13, List.headD, List.tail]
  omega
def a14 : Row := ((-39), [0, 0, 0, 0, 0, 0, 0, 1])
theorem a14_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ p-39) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a14 := by
  simp only [eval, dot, familyValues, a14, List.headD, List.tail]
  omega
def a15 : Row := ((-28), [1, 0, 0, 1])
theorem a15_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n4-28) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a15 := by
  simp only [eval, dot, familyValues, a15, List.headD, List.tail]
  omega
def a16 : Row := (0, [1])
theorem a16_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a16 := by
  simp only [eval, dot, familyValues, a16, List.headD, List.tail]
  omega
def a17 : Row := (4, [0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 1, -1])
theorem a17_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n1+m4+2*p+d-dd+4) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a17 := by
  simp only [eval, dot, familyValues, a17, List.headD, List.tail]
  omega
def a18 : Row := (0, [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 1])
theorem a18_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 2*p-dd+vertices) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a18 := by
  simp only [eval, dot, familyValues, a18, List.headD, List.tail]
  omega
def a19 : Row := (4, [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1])
theorem a19_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n1+m4+d-vertices+4) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a19 := by
  simp only [eval, dot, familyValues, a19, List.headD, List.tail]
  omega
def a20 : Row := ((-22), [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1])
theorem a20_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n1+r9+d-vertices-22) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a20 := by
  simp only [eval, dot, familyValues, a20, List.headD, List.tail]
  omega
def a21 : Row := (10, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, -2])
theorem a21_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n0+r9+2*d-2*vertices+10) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a21 := by
  simp only [eval, dot, familyValues, a21, List.headD, List.tail]
  omega
def a22 : Row := ((-96), [0, 0, 0, 3, 1])
theorem a22_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 3*n4+m4-96) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a22 := by
  simp only [eval, dot, familyValues, a22, List.headD, List.tail]
  omega
def a23 : Row := ((-29), [0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, -2])
theorem a23_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ m4+t0+2*p-2*dd-29) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a23 := by
  simp only [eval, dot, familyValues, a23, List.headD, List.tail]
  omega
def a24 : Row := ((-55), [1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, -2])
theorem a24_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+t0+2*p+r9-2*dd-55) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a24 := by
  simp only [eval, dot, familyValues, a24, List.headD, List.tail]
  omega
def a25 : Row := (10, [1, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, -2])
theorem a25_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n0+4*p+r9-2*dd+10) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a25 := by
  simp only [eval, dot, familyValues, a25, List.headD, List.tail]
  omega
def a26 : Row := ((-22), [1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 1, -1])
theorem a26_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n1+2*p+r9+d-dd-22) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a26 := by
  simp only [eval, dot, familyValues, a26, List.headD, List.tail]
  omega
def a27 : Row := (36, [0, 1, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, -2])
theorem a27_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n0+m4+4*p-2*dd+36) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a27 := by
  simp only [eval, dot, familyValues, a27, List.headD, List.tail]
  omega
def a28 : Row := ((-42), [0, 0, 0, 1, 1])
theorem a28_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n4+m4-42) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a28 := by
  simp only [eval, dot, familyValues, a28, List.headD, List.tail]
  omega
def a29 : Row := (3, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4])
theorem a29_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c-4*g+3) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a29 := by
  simp only [eval, dot, familyValues, a29, List.headD, List.tail]
  omega
def a30 : Row := (36, [0, 1, 0, 0, 1, 0, 0, 4, 0, 0, 0, 2, -2])
theorem a30_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n0+m4+4*p+2*d-2*dd+36) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a30 := by
  simp only [eval, dot, familyValues, a30, List.headD, List.tail]
  omega
def a31 : Row := ((-24), [1, 2, 0, 0, 2, 0, 0, 4, 0, 0, 0, 2, -2])
theorem a31_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a31 := by
  simp only [eval, dot, familyValues, a31, List.headD, List.tail]
  omega
def a32 : Row := (36, [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2])
theorem a32_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n0+m4+2*d-2*vertices+36) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a32 := by
  simp only [eval, dot, familyValues, a32, List.headD, List.tail]
  omega
def a33 : Row := ((-95), [0, 0, 0, 3, 1])
theorem a33_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 3*n4+m4-95) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a33 := by
  simp only [eval, dot, familyValues, a33, List.headD, List.tail]
  omega
def a34 : Row := ((-12), [0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
theorem a34_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ e4-12) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a34 := by
  simp only [eval, dot, familyValues, a34, List.headD, List.tail]
  omega
def a35 : Row := ((-2), [0, 0, 0, 0, 0, 1])
theorem a35_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ q4-2) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a35 := by
  simp only [eval, dot, familyValues, a35, List.headD, List.tail]
  omega
def a36 : Row := ((-39), [0, 0, 0, 1, 1])
theorem a36_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ n4+m4-39) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a36 := by
  simp only [eval, dot, familyValues, a36, List.headD, List.tail]
  omega
def a37 : Row := ((-92), [0, 0, 0, 3, 1])
theorem a37_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 3*n4+m4-92) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a37 := by
  simp only [eval, dot, familyValues, a37, List.headD, List.tail]
  omega
def a38 : Row := ((-121), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
theorem a38_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ dd-121) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a38 := by
  simp only [eval, dot, familyValues, a38, List.headD, List.tail]
  omega
def a39 : Row := ((-88), [1, 1, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, -2])
theorem a39_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a39 := by
  simp only [eval, dot, familyValues, a39, List.headD, List.tail]
  omega
def a40 : Row := ((-140), [3, 1, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, -2])
theorem a40_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 3*c+n0+t0+2*p+2*r9-2*dd-140) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a40 := by
  simp only [eval, dot, familyValues, a40, List.headD, List.tail]
  omega
def a41 : Row := ((-93), [0, 0, 0, 3, 1, 3])
theorem a41_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 3*n4+m4+3*q4-93) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a41 := by
  simp only [eval, dot, familyValues, a41, List.headD, List.tail]
  omega
def a42 : Row := ((-34), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
theorem a42_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ r9-34) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a42 := by
  simp only [eval, dot, familyValues, a42, List.headD, List.tail]
  omega
def a43 : Row := ((-264), [0, 2, 0, 0, 2, 0, 0, 4, 0, 0, 0, 2])
theorem a43_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 2*n0+2*m4+4*p+2*d-264) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a43 := by
  simp only [eval, dot, familyValues, a43, List.headD, List.tail]
  omega
def a44 : Row := ((-3), [0, 0, 0, 0, 0, 1])
theorem a44_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ q4-3) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a44 := by
  simp only [eval, dot, familyValues, a44, List.headD, List.tail]
  omega
def a45 : Row := ((-316), [2, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2])
theorem a45_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a45 := by
  simp only [eval, dot, familyValues, a45, List.headD, List.tail]
  omega
def a46 : Row := (386, [0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1])
theorem a46_valid {c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int} (h : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) :
    0 ≤ eval (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) a46 := by
  simp only [eval, dot, familyValues, a46, List.headD, List.tail]
  omega
end Matmul4x4.Proofs.FamilyAffineRows
