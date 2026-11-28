import Matmul4x4.Proofs.FamilyAffineRows
import Matmul4x4.Proofs.Cap448FamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.AffineCertificate Matmul4x4.Proofs.FamilyAffineRows
private def profiles : List (List (Nat × Int)) := [[(7,35), (0,0), (14,52)], [(7,36), (0,0), (14,50)], [(7,36), (0,0), (14,51)], [(7,36), (0,1), (14,51)], [(7,36), (0,1), (14,52)], [(7,36), (0,2), (14,52)], [(7,37), (0,0), (14,48)], [(7,37), (0,1), (14,49)], [(7,37), (0,2), (14,50)], [(7,37), (0,3), (14,51)], [(7,38), (0,0), (14,46)], [(7,38), (0,1), (14,47)], [(7,38), (0,2), (14,48)], [(7,38), (0,3), (14,49)], [(7,39), (0,0), (14,43)], [(7,39), (0,1), (14,44)], [(7,40), (0,2), (14,43)], [(7,40), (0,2), (14,44)]]
private theorem excludeProfiles (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (excluded : ¬FamilyInt p c vertices) :
    ∀ eqs ∈ profiles, (∀ (e : Nat × Int), e ∈ eqs →
      value (familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices) e.1 = e.2) → False := by
  intro eqs hm he
  simp only [profiles, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply excluded
    simp only [FamilyInt]
    have hp := he (7, _) (List.Mem.head _)
    have hc := he (0, _) (List.Mem.tail _ (List.Mem.head _))
    have hv := he (14, _) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    dsimp [familyValues, value] at hp hc hv
    simp [hp,hc,hv]


private def certcase01000 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase01000 : certcase01000.check [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] [] = true := rfl

theorem case01000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase01000.sound xs _ checkedcase01000 h

private def certcase01001 : Tree :=
  .split 7 35 (.split 14 51 (.close [(0,4), (1,8), (9,5), (14,4), (22,1)]) (.split 12 121 (.close [(0,4), (10,5), (23,1)]) (.split 0 0 (.split 11 2 (.split 4 15 (.split 3 28 (.split 2 31 (.split 8 35 (.close [(0,4), (1,4), (3,4), (6,1), (7,3), (13,2), (18,1), (22,3)]) (.split 7 34 (.close [(0,2), (2,1), (4,1), (5,1), (7,1), (19,1)]) (.split 0 (-1) (.close [(0,1), (18,1)]) (.split 14 52 (.witness [(7,35), (0,0), (14,52)]) (.close [(0,1), (4,1), (6,1), (7,1), (25,1)]))))) (.close [(0,5), (2,1), (4,6), (5,13), (10,6), (11,5), (12,3), (13,6), (17,1), (18,5), (25,6), (27,1)])) (.close [(0,10), (2,1), (3,10), (4,18), (5,12), (9,10), (10,1), (11,5), (12,10), (20,1), (21,9), (22,1), (25,9)])) (.close [(0,5), (2,17), (3,13), (6,5), (7,6), (8,6), (9,5), (10,3), (11,6), (15,1), (16,5), (25,1)])) (.close [(0,2), (1,4), (2,4), (4,1), (5,2), (7,2), (9,1), (10,2), (22,2), (24,2)])) (.split 14 52 (.close [(0,4), (1,5), (4,8), (17,4), (25,1)]) (.split 0 1 (.split 7 34 (.close [(0,10), (3,7), (8,4), (9,4), (11,2), (12,4), (16,4), (26,4), (27,3)]) (.split 12 122 (.close [(0,4), (4,5), (28,1)]) (.close [(0,4), (2,4), (3,2), (7,1), (9,2), (10,2), (12,1), (13,2), (21,2), (27,2)]))) (.close [(0,7), (5,10), (7,4), (8,4), (10,2), (11,4), (15,4), (25,4), (26,3)])))))) (.split 14 49 (.split 7 36 (.close [(0,8), (1,4), (10,5), (15,4), (23,1)]) (.split 14 47 (.close [(0,20), (4,16), (6,16), (7,16), (8,8), (9,16), (11,5), (12,16), (15,8), (16,20), (21,16), (24,9)]) (.split 7 37 (.split 0 1 (.split 0 0 (.close [(0,4), (3,4), (4,9), (7,2), (9,2), (10,2), (11,1), (12,2), (22,2), (24,2)]) (.split 14 48 (.close [(0,4), (1,5), (3,8), (20,4), (28,1)]) (.close [(0,4), (2,4), (5,9), (8,2), (10,2), (11,2), (12,1), (13,2), (23,2), (25,2)]))) (.close [(0,5), (1,8), (4,4), (18,4), (26,1)])) (.close [(0,13), (1,4), (5,10), (7,10), (8,10), (9,5), (10,10), (15,8), (20,2), (22,10), (25,4)])))) (.split 7 36 (.split 14 50 (.split 0 0 (.split 12 121 (.close [(0,4), (13,5), (26,1)]) (.split 0 (-1) (.close [(0,1), (14,1)]) (.witness [(7,36), (0,0), (14,50)]))) (.close [(0,5), (1,4), (2,8), (17,4), (25,1)])) (.split 0 1 (.split 12 122 (.close [(0,16), (2,20), (5,45), (6,10), (8,10), (9,10), (10,5), (11,10), (21,10), (23,10), (26,4)]) (.split 0 0 (.close [(0,4), (1,4), (6,1), (7,2), (9,2), (10,2), (11,1), (12,2), (17,2), (24,2)]) (.split 13 0 (.close [(0,4), (1,1), (14,1)]) (.split 14 51 (.witness [(7,36), (0,1), (14,51)]) (.close [(0,4), (4,4), (8,9), (9,2), (11,2), (12,2), (13,1), (14,2), (24,2), (26,2)]))))) (.split 14 51 (.close [(0,4), (1,5), (3,8), (18,4), (26,1)]) (.split 0 2 (.split 12 123 (.close [(0,4), (3,5), (28,1)]) (.split 13 0 (.close [(0,4), (4,1), (15,1)]) (.split 4 16 (.split 14 52 (.witness [(7,36), (0,2), (14,52)]) (.close [(0,4), (4,4), (10,9), (11,2), (13,2), (14,2), (15,1), (16,2), (26,2), (28,2)])) (.close [(0,4), (2,12), (3,12), (9,3), (10,6), (12,6), (13,6), (14,3), (15,6), (20,6), (26,2)])))) (.close [(0,12), (4,9), (7,2), (9,6), (10,2), (11,3), (12,6), (16,4), (17,2), (23,2), (26,4), (27,4)]))))) (.close [(0,13), (1,4), (3,10), (5,10), (6,10), (7,5), (8,10), (13,8), (18,2), (20,10), (23,4)])))

private theorem checkedcase01001 : certcase01001.check [a0, a15, a1, a2, a3, a4, a5, a16, a6, a17, a12, a8, a18, a19, a20, a21, a22, a9, a23, a24, a13] profiles = true := rfl

theorem case01001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a4, a5, a16, a6, a17, a12, a8, a18, a19, a20, a21, a22, a9, a23, a24, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a21_valid hvc9) (Valid.cons (a22_valid hqov) (Valid.cons (a9_valid hqfinal) (Valid.cons (a23_valid hca) (Valid.cons (a24_valid hcc) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))))))))))

  exact certcase01001.soundWith xs _ checkedcase01001 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase01010 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase01010 : certcase01010.check [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] [] = true := rfl

theorem case01010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase01010.sound xs _ checkedcase01010 h

private def certcase01011 : Tree :=
  .split 7 36 (.split 14 49 (.close [(0,4), (1,8), (8,5), (13,4), (19,1)]) (.split 7 35 (.split 14 51 (.close [(0,4), (1,8), (10,5), (15,4), (21,1)]) (.split 7 34 (.close [(0,6), (6,4), (7,4), (8,4), (9,2), (10,4), (11,7), (13,4), (14,2), (21,2), (22,3)]) (.close [(0,13), (1,14), (6,10), (7,10), (8,10), (9,5), (10,10), (13,6), (17,4), (18,5), (21,5), (22,4)]))) (.split 12 121 (.close [(0,4), (10,5), (21,1)]) (.split 0 0 (.split 0 (-1) (.close [(0,1), (12,1)]) (.split 14 50 (.witness [(7,36), (0,0), (14,50)]) (.close [(0,4), (2,4), (3,2), (4,5), (8,2), (9,2), (10,2), (11,1), (12,2), (19,2), (20,1), (23,1)]))) (.split 14 50 (.close [(0,4), (1,5), (5,8), (17,4), (23,1)]) (.close [(0,14), (3,13), (7,10), (8,10), (9,10), (10,5), (11,10), (14,6), (18,4), (19,5), (22,5), (23,4)])))))) (.split 0 0 (.split 14 47 (.close [(0,20), (3,16), (5,16), (6,16), (7,8), (8,16), (9,5), (10,16), (13,8), (14,20), (18,16), (20,9)]) (.close [(0,4), (1,4), (2,9), (3,2), (5,2), (6,2), (7,1), (8,2), (16,2), (18,2)])) (.split 7 37 (.split 14 48 (.close [(0,4), (1,8), (2,5), (15,4), (21,1)]) (.split 0 1 (.close [(0,4), (1,4), (4,9), (5,2), (7,2), (8,2), (9,1), (10,2), (18,2), (20,2)]) (.close [(0,12), (2,5), (5,2), (7,6), (8,6), (9,3), (10,6), (13,4), (14,4), (19,2), (21,2), (22,4)]))) (.close [(0,15), (3,14), (5,14), (6,14), (7,7), (8,14), (10,4), (12,10), (13,2), (18,14), (20,6)])))

private theorem checkedcase01011 : certcase01011.check [a0, a15, a1, a2, a3, a4, a16, a6, a17, a12, a8, a18, a19, a21, a22, a9, a25, a13] profiles = true := rfl

theorem case01011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a4, a16, a6, a17, a12, a8, a18, a19, a21, a22, a9, a25, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a22_valid hqov) (Valid.cons (a9_valid hqfinal) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))

  exact certcase01011.soundWith xs _ checkedcase01011 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase01100 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase01100 : certcase01100.check [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] [] = true := rfl

theorem case01100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase01100.sound xs _ checkedcase01100 h

private def certcase01101 : Tree :=
  .split 7 36 (.split 7 35 (.split 14 51 (.close [(0,4), (1,8), (9,5), (15,4), (22,1)]) (.split 7 34 (.close [(0,6), (5,4), (6,4), (7,4), (8,2), (9,4), (10,7), (12,2), (13,2), (14,2), (22,2), (23,3)]) (.close [(0,13), (1,14), (5,10), (6,10), (7,10), (8,5), (9,10), (14,3), (17,5), (18,5), (19,2), (22,5), (23,4)]))) (.split 14 49 (.close [(0,4), (2,8), (9,5), (15,4), (22,1)]) (.split 12 121 (.close [(0,4), (10,5), (23,1)]) (.split 0 0 (.split 0 (-1) (.close [(0,1), (12,1)]) (.split 14 50 (.witness [(7,36), (0,0), (14,50)]) (.close [(0,4), (2,4), (3,2), (5,5), (8,2), (9,2), (10,2), (11,1), (12,2), (20,1), (21,1), (22,1), (25,1)]))) (.split 14 50 (.close [(0,4), (1,5), (5,8), (18,4), (25,1)]) (.close [(0,14), (4,13), (7,10), (8,10), (9,10), (10,5), (11,10), (14,1), (15,5), (19,4), (21,5), (24,5), (25,4)])))))) (.split 0 0 (.split 14 47 (.close [(0,20), (3,16), (5,16), (6,16), (7,8), (8,16), (9,5), (10,16), (14,8), (15,20), (20,16), (22,9)]) (.close [(0,4), (1,4), (2,9), (3,2), (5,2), (6,2), (7,1), (8,2), (18,2), (20,2)])) (.split 7 37 (.split 0 1 (.split 14 48 (.close [(0,4), (2,8), (3,5), (17,4), (24,1)]) (.close [(0,4), (1,4), (4,9), (5,2), (7,2), (8,2), (9,1), (10,2), (20,2), (22,2)])) (.close [(0,12), (1,5), (4,2), (6,6), (7,6), (8,3), (9,6), (12,2), (13,2), (14,4), (20,2), (22,2), (23,4)])) (.close [(0,15), (3,14), (5,14), (6,14), (7,7), (8,14), (10,4), (13,10), (14,2), (20,14), (22,6)])))

private theorem checkedcase01101 : certcase01101.check [a0, a15, a1, a2, a3, a4, a16, a6, a17, a26, a12, a8, a18, a19, a20, a21, a22, a9, a27, a13] profiles = true := rfl

theorem case01101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a4, a16, a6, a17, a26, a12, a8, a18, a19, a20, a21, a22, a9, a27, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a21_valid hvc9) (Valid.cons (a22_valid hqov) (Valid.cons (a9_valid hqfinal) (Valid.cons (a27_valid hcb) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))))

  exact certcase01101.soundWith xs _ checkedcase01101 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase01110 : Tree :=
  .close [(0,26), (1,26), (2,26), (3,13), (4,26), (5,9), (6,26), (7,26), (8,13), (9,26), (10,10), (11,25)]

private theorem checkedcase01110 : certcase01110.check [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] [] = true := rfl

theorem case01110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a9_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs)))))))))))))

  exact certcase01110.sound xs _ checkedcase01110 h

private def certcase01111 : Tree :=
  .split 7 36 (.split 14 49 (.close [(0,4), (1,8), (8,5), (13,4), (19,1)]) (.split 7 35 (.split 14 51 (.close [(0,4), (1,8), (10,5), (15,4), (21,1)]) (.split 7 34 (.close [(0,6), (6,4), (7,4), (8,4), (9,2), (10,4), (11,7), (13,4), (14,2), (21,2), (22,3)]) (.close [(0,13), (1,14), (6,10), (7,10), (8,10), (9,5), (10,10), (13,6), (17,4), (18,5), (21,5), (22,4)]))) (.split 0 0 (.split 12 121 (.close [(0,4), (11,5), (22,1)]) (.split 0 (-1) (.close [(0,1), (12,1)]) (.split 14 50 (.witness [(7,36), (0,0), (14,50)]) (.close [(0,4), (2,2), (3,4), (4,5), (8,2), (9,2), (10,2), (11,1), (12,2), (19,2), (20,1), (23,1)])))) (.split 14 50 (.close [(0,4), (1,5), (4,8), (16,4), (22,1)]) (.close [(0,14), (2,13), (6,10), (7,10), (8,10), (9,5), (10,10), (13,6), (17,4), (18,5), (21,5), (22,4)]))))) (.split 0 0 (.split 14 47 (.close [(0,20), (3,16), (5,16), (6,16), (7,8), (8,16), (9,5), (10,16), (13,8), (14,20), (18,16), (20,9)]) (.close [(0,4), (1,4), (2,9), (3,2), (5,2), (6,2), (7,1), (8,2), (16,2), (18,2)])) (.split 7 37 (.split 14 48 (.close [(0,4), (1,8), (2,5), (15,4), (21,1)]) (.split 0 1 (.close [(0,4), (1,4), (4,9), (5,2), (7,2), (8,2), (9,1), (10,2), (18,2), (20,2)]) (.close [(0,12), (2,5), (5,2), (7,6), (8,6), (9,3), (10,6), (13,4), (14,4), (19,2), (21,2), (22,4)]))) (.close [(0,15), (3,14), (5,14), (6,14), (7,7), (8,14), (10,4), (12,10), (13,2), (18,14), (20,6)])))

private theorem checkedcase01111 : certcase01111.check [a0, a15, a1, a2, a3, a4, a16, a6, a17, a12, a8, a18, a19, a21, a22, a9, a25, a13] profiles = true := rfl

theorem case01111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a1, a2, a3, a4, a16, a6, a17, a12, a8, a18, a19, a21, a22, a9, a25, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a1_valid hspill) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a12_valid hm9) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a22_valid hqov) (Valid.cons (a9_valid hqfinal) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))

  exact certcase01111.soundWith xs _ checkedcase01111 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

end Matmul4x4.Proofs.Cap448FamilyCounts
