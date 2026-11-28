import Matmul4x4.Proofs.FamilyAffineRows
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.AffineCertificate Matmul4x4.Proofs.FamilyAffineRows

private def certcase00000 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,25), (11,10)]

private theorem checkedcase00000 : certcase00000.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] [] = true := rfl

theorem case00000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))

  exact certcase00000.sound xs _ checkedcase00000 h

private def certcase00001 : Tree :=
  .close [(0,14), (1,14), (2,14), (3,7), (4,14), (5,4), (6,10), (7,2), (8,14), (9,15), (10,6)]

private theorem checkedcase00001 : certcase00001.check [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] [] = true := rfl

theorem case00001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))

  exact certcase00001.sound xs _ checkedcase00001 h

private def certcase00010 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,25), (11,10)]

private theorem checkedcase00010 : certcase00010.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] [] = true := rfl

theorem case00010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))

  exact certcase00010.sound xs _ checkedcase00010 h

private def certcase00011 : Tree :=
  .close [(0,14), (1,14), (2,14), (3,7), (4,14), (5,4), (6,10), (7,2), (8,14), (9,15), (10,6)]

private theorem checkedcase00011 : certcase00011.check [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] [] = true := rfl

theorem case00011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))

  exact certcase00011.sound xs _ checkedcase00011 h

private def certcase00100 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,25), (11,10)]

private theorem checkedcase00100 : certcase00100.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] [] = true := rfl

theorem case00100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))

  exact certcase00100.sound xs _ checkedcase00100 h

private def certcase00101 : Tree :=
  .close [(0,14), (1,14), (2,14), (3,7), (4,14), (5,4), (6,10), (7,2), (8,14), (9,15), (10,6)]

private theorem checkedcase00101 : certcase00101.check [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] [] = true := rfl

theorem case00101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))

  exact certcase00101.sound xs _ checkedcase00101 h

private def certcase00110 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,25), (11,10)]

private theorem checkedcase00110 : certcase00110.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] [] = true := rfl

theorem case00110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a9, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))

  exact certcase00110.sound xs _ checkedcase00110 h

private def certcase00111 : Tree :=
  .close [(0,14), (1,14), (2,14), (3,7), (4,14), (5,4), (6,10), (7,2), (8,14), (9,15), (10,6)]

private theorem checkedcase00111 : certcase00111.check [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] [] = true := rfl

theorem case00111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a6, a12, a8, a9, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))

  exact certcase00111.sound xs _ checkedcase00111 h

end Matmul4x4.Proofs.FiveFamilyCounts
