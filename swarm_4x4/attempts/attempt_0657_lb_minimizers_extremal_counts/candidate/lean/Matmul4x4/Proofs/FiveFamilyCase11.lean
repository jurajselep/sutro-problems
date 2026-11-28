import Matmul4x4.Proofs.FamilyAffineRows
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.AffineCertificate Matmul4x4.Proofs.FamilyAffineRows
private def profiles : List (List (Nat × Int)) := [[(7,36), (0,0), (14,50)], [(7,36), (0,1), (14,51)], [(7,37), (0,2), (14,50)], [(7,38), (0,2), (14,48)], [(7,40), (0,2), (14,43)]]
private theorem excludeProfiles (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (excluded : ¬FamilyInt p c vertices) :
    ∀ eqs ∈ profiles, (∀ (e : Nat × Int), e ∈ eqs →
      value (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) e.1 = e.2) → False := by
  intro eqs hm he
  simp only [profiles, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals
    apply excluded
    simp only [FamilyInt]
    have hp := he (7, _) (List.Mem.head _)
    have hc := he (0, _) (List.Mem.tail _ (List.Mem.head _))
    have hv := he (14, _) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    dsimp [familyValues, value] at hp hc hv
    simp [hp,hc,hv]


private def certcase11000 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase11000 : certcase11000.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] [] = true := rfl

theorem case11000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a28_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase11000.sound xs _ checkedcase11000 h

private def certcase11001 : Tree :=
  .split 7 35 (.split 14 51 (.close [(0,4), (1,8), (9,5), (13,4), (19,1)]) (.split 12 121 (.close [(0,4), (10,5), (20,1)]) (.split 0 0 (.close [(0,4), (1,4), (2,2), (3,1), (5,2), (6,2), (8,1), (9,2), (16,2), (20,2)]) (.split 14 52 (.close [(0,4), (1,5), (4,8), (16,4), (22,1)]) (.close [(0,2), (1,1), (4,1), (6,2), (7,2), (9,1), (10,2), (17,2), (21,2), (22,1)]))))) (.split 14 49 (.split 7 36 (.close [(0,8), (1,4), (10,5), (14,4), (20,1)]) (.split 14 47 (.close [(0,20), (4,16), (6,16), (7,16), (8,8), (9,16), (11,5), (12,16), (14,8), (15,20), (19,16), (21,9)]) (.split 7 37 (.split 0 1 (.split 0 0 (.close [(0,4), (3,4), (4,9), (7,2), (9,2), (10,2), (11,1), (12,2), (20,2), (22,2)]) (.split 14 48 (.close [(0,4), (1,5), (3,8), (19,4), (25,1)]) (.close [(0,4), (2,4), (5,9), (8,2), (10,2), (11,2), (12,1), (13,2), (21,2), (23,2)]))) (.close [(0,5), (1,8), (4,4), (17,4), (23,1)])) (.close [(0,13), (1,4), (5,10), (7,10), (8,10), (9,5), (10,10), (14,8), (18,2), (20,10), (22,4)])))) (.split 7 36 (.split 14 50 (.split 0 0 (.split 12 121 (.close [(0,4), (13,5), (23,1)]) (.split 0 (-1) (.close [(0,1), (14,1)]) (.witness [(7,36), (0,0), (14,50)]))) (.close [(0,5), (1,4), (2,8), (16,4), (22,1)])) (.split 0 1 (.split 12 122 (.close [(0,16), (2,20), (5,45), (6,10), (8,10), (9,10), (10,5), (11,10), (19,10), (21,10), (23,4)]) (.split 0 0 (.close [(0,4), (1,4), (6,1), (7,2), (9,2), (10,2), (11,1), (12,2), (16,2), (22,2)]) (.split 13 0 (.close [(0,4), (1,1), (14,1)]) (.split 14 51 (.witness [(7,36), (0,1), (14,51)]) (.close [(0,4), (4,4), (8,9), (9,2), (11,2), (12,2), (13,1), (14,2), (22,2), (24,2)]))))) (.split 14 51 (.close [(0,4), (1,5), (3,8), (17,4), (23,1)]) (.split 12 123 (.close [(0,4), (2,5), (24,1)]) (.close [(0,102), (1,90), (7,40), (9,120), (10,40), (11,60), (12,120), (16,35), (19,80), (20,5), (21,40), (23,80), (24,32)]))))) (.close [(0,13), (1,4), (3,10), (5,10), (6,10), (7,5), (8,10), (12,8), (16,2), (18,10), (20,4)])))

private theorem checkedcase11001 : certcase11001.check [a0, a15, a1, a2, a3, a46, a5, a16, a6, a12, a8, a18, a19, a21, a33, a28, a24, a13] profiles = true := rfl

theorem case11001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a46, a5, a16, a6, a12, a8, a18, a19, a21, a33, a28, a24, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a33_valid hqov) (Valid.cons (a28_valid hqfinal) (Valid.cons (a24_valid hcc) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))

  exact certcase11001.soundWith xs _ checkedcase11001 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase11010 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase11010 : certcase11010.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] [] = true := rfl

theorem case11010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a28_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase11010.sound xs _ checkedcase11010 h

private def certcase11011 : Tree :=
  .split 7 36 (.split 14 49 (.close [(0,4), (1,8), (8,5), (13,4), (19,1)]) (.split 7 35 (.close [(0,6), (4,4), (5,4), (6,4), (7,2), (8,4), (9,7), (11,4), (12,2), (19,2), (20,3)]) (.split 0 0 (.close [(0,3), (1,10), (2,8), (5,4), (6,4), (7,4), (8,2), (9,4), (16,4), (17,2), (20,2), (21,1)]) (.close [(0,7), (3,6), (5,4), (6,4), (7,4), (8,2), (9,4), (12,4), (13,2), (20,2), (21,3)])))) (.split 0 0 (.split 14 47 (.close [(0,20), (3,16), (5,16), (6,16), (7,8), (8,16), (9,5), (10,16), (13,8), (14,20), (18,16), (20,9)]) (.close [(0,4), (1,4), (2,9), (3,2), (5,2), (6,2), (7,1), (8,2), (16,2), (18,2)])) (.split 7 37 (.split 14 48 (.close [(0,4), (1,8), (2,5), (15,4), (21,1)]) (.split 0 1 (.close [(0,4), (1,4), (4,9), (5,2), (7,2), (8,2), (9,1), (10,2), (18,2), (20,2)]) (.close [(0,12), (2,5), (5,2), (7,6), (8,6), (9,3), (10,6), (13,4), (14,4), (19,2), (21,2), (22,4)]))) (.close [(0,15), (3,14), (5,14), (6,14), (7,7), (8,14), (10,4), (12,10), (13,2), (18,14), (20,6)])))

private theorem checkedcase11011 : certcase11011.check [a0, a15, a1, a2, a3, a46, a16, a6, a17, a12, a8, a18, a19, a21, a33, a28, a25, a13] [] = true := rfl

theorem case11011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a46, a16, a6, a17, a12, a8, a18, a19, a21, a33, a28, a25, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a33_valid hqov) (Valid.cons (a28_valid hqfinal) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))

  exact certcase11011.sound xs _ checkedcase11011 h

private def certcase11100 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase11100 : certcase11100.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] [] = true := rfl

theorem case11100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a28_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase11100.sound xs _ checkedcase11100 h

private def certcase11101 : Tree :=
  .split 7 36 (.split 14 49 (.close [(0,4), (1,8), (8,5), (14,4), (21,1)]) (.split 7 35 (.close [(0,6), (4,4), (5,4), (6,4), (7,2), (8,4), (9,7), (11,2), (12,2), (13,2), (21,2), (22,3)]) (.split 0 0 (.close [(0,3), (1,10), (2,8), (5,4), (6,4), (7,4), (8,2), (9,4), (17,2), (18,2), (19,2), (22,2), (23,1)]) (.close [(0,7), (3,6), (5,4), (6,4), (7,4), (8,2), (9,4), (12,2), (13,2), (14,2), (22,2), (23,3)])))) (.split 7 37 (.split 14 47 (.close [(0,4), (1,8), (9,5), (15,4), (22,1)]) (.split 0 0 (.close [(0,4), (1,4), (3,9), (4,2), (6,2), (7,2), (8,1), (9,2), (19,2), (21,2)]) (.split 14 48 (.close [(0,4), (1,5), (3,8), (17,4), (24,1)]) (.split 0 1 (.close [(0,4), (1,4), (5,9), (6,2), (8,2), (9,2), (10,1), (11,2), (21,2), (23,2)]) (.close [(0,12), (4,5), (6,2), (8,6), (9,6), (10,3), (11,6), (14,2), (15,2), (16,4), (22,2), (24,2), (25,4)]))))) (.close [(0,15), (2,14), (4,14), (5,14), (6,7), (7,14), (9,4), (12,10), (13,2), (19,14), (21,6)]))

private theorem checkedcase11101 : certcase11101.check [a0, a15, a1, a2, a3, a46, a16, a6, a17, a26, a12, a8, a18, a19, a20, a21, a33, a28, a27, a13] [] = true := rfl

theorem case11101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a46, a16, a6, a17, a26, a12, a8, a18, a19, a20, a21, a33, a28, a27, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a21_valid hvc9) (Valid.cons (a33_valid hqov) (Valid.cons (a28_valid hqfinal) (Valid.cons (a27_valid hcb) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))))

  exact certcase11101.sound xs _ checkedcase11101 h

private def certcase11110 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase11110 : certcase11110.check [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] [] = true := rfl

theorem case11110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a46, a5, a6, a7, a8, a28, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a28_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase11110.sound xs _ checkedcase11110 h

private def certcase11111 : Tree :=
  .split 7 36 (.split 14 49 (.close [(0,4), (1,8), (8,5), (13,4), (19,1)]) (.split 7 35 (.close [(0,6), (4,4), (5,4), (6,4), (7,2), (8,4), (9,7), (11,4), (12,2), (19,2), (20,3)]) (.split 0 0 (.close [(0,3), (1,10), (2,8), (5,4), (6,4), (7,4), (8,2), (9,4), (16,4), (17,2), (20,2), (21,1)]) (.close [(0,7), (3,6), (5,4), (6,4), (7,4), (8,2), (9,4), (12,4), (13,2), (20,2), (21,3)])))) (.split 0 0 (.split 14 47 (.close [(0,20), (3,16), (5,16), (6,16), (7,8), (8,16), (9,5), (10,16), (13,8), (14,20), (18,16), (20,9)]) (.close [(0,4), (1,4), (2,9), (3,2), (5,2), (6,2), (7,1), (8,2), (16,2), (18,2)])) (.split 7 37 (.split 14 48 (.close [(0,4), (1,8), (2,5), (15,4), (21,1)]) (.split 0 1 (.close [(0,4), (1,4), (4,9), (5,2), (7,2), (8,2), (9,1), (10,2), (18,2), (20,2)]) (.close [(0,12), (2,5), (5,2), (7,6), (8,6), (9,3), (10,6), (13,4), (14,4), (19,2), (21,2), (22,4)]))) (.close [(0,15), (3,14), (5,14), (6,14), (7,7), (8,14), (10,4), (12,10), (13,2), (18,14), (20,6)])))

private theorem checkedcase11111 : certcase11111.check [a0, a15, a1, a2, a3, a46, a16, a6, a17, a12, a8, a18, a19, a21, a33, a28, a25, a13] [] = true := rfl

theorem case11111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a46, a16, a6, a17, a12, a8, a18, a19, a21, a33, a28, a25, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a33_valid hqov) (Valid.cons (a28_valid hqfinal) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))

  exact certcase11111.sound xs _ checkedcase11111 h

end Matmul4x4.Proofs.FiveFamilyCounts
