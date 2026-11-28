import Matmul4x4.Proofs.FamilyAffineRows
import Matmul4x4.Proofs.Cap448FamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.AffineCertificate Matmul4x4.Proofs.FamilyAffineRows

private def certcase20000 : Tree :=
  .split 7 40 (.split 0 2 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (13,10)]) (.close [(0,13), (1,16), (7,1), (14,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (13,10)])

private theorem checkedcase20000 : certcase20000.check [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] [] = true := rfl

theorem case20000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))

  exact certcase20000.sound xs _ checkedcase20000 h

private def certcase20001 : Tree :=
  .close [(0,8), (1,18), (2,18), (3,9), (4,18), (5,8), (6,10), (7,9), (8,18), (9,5), (10,3), (11,25), (12,7)]

private theorem checkedcase20001 : certcase20001.check [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] [] = true := rfl

theorem case20001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))

  exact certcase20001.sound xs _ checkedcase20001 h

private def certcase20010 : Tree :=
  .split 7 40 (.split 0 2 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (13,10)]) (.close [(0,13), (1,16), (7,1), (14,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (13,10)])

private theorem checkedcase20010 : certcase20010.check [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] [] = true := rfl

theorem case20010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))

  exact certcase20010.sound xs _ checkedcase20010 h

private def certcase20011 : Tree :=
  .close [(0,8), (1,18), (2,18), (3,9), (4,18), (5,8), (6,10), (7,9), (8,18), (9,5), (10,3), (11,25), (12,7)]

private theorem checkedcase20011 : certcase20011.check [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] [] = true := rfl

theorem case20011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))

  exact certcase20011.sound xs _ checkedcase20011 h

private def certcase20100 : Tree :=
  .split 7 40 (.split 0 2 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (13,10)]) (.close [(0,13), (1,16), (7,1), (14,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (13,10)])

private theorem checkedcase20100 : certcase20100.check [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] [] = true := rfl

theorem case20100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))

  exact certcase20100.sound xs _ checkedcase20100 h

private def certcase20101 : Tree :=
  .close [(0,8), (1,18), (2,18), (3,9), (4,18), (5,8), (6,10), (7,9), (8,18), (9,5), (10,3), (11,25), (12,7)]

private theorem checkedcase20101 : certcase20101.check [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] [] = true := rfl

theorem case20101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))

  exact certcase20101.sound xs _ checkedcase20101 h

private def certcase20110 : Tree :=
  .split 7 40 (.split 0 2 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (13,10)]) (.close [(0,13), (1,16), (7,1), (14,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (13,10)])

private theorem checkedcase20110 : certcase20110.check [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] [] = true := rfl

theorem case20110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a5, a6, a7, a8, a35, a36, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))

  exact certcase20110.sound xs _ checkedcase20110 h

private def certcase20111 : Tree :=
  .close [(0,8), (1,18), (2,18), (3,9), (4,18), (5,8), (6,10), (7,9), (8,18), (9,5), (10,3), (11,25), (12,7)]

private theorem checkedcase20111 : certcase20111.check [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] [] = true := rfl

theorem case20111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a4, a6, a17, a8, a35, a37, a36, a10, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))

  exact certcase20111.sound xs _ checkedcase20111 h

end Matmul4x4.Proofs.Cap448FamilyCounts
