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


private def certcase21000 : Tree :=
  .split 7 39 (.split 0 1 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (14,10)]) (.close [(0,13), (1,16), (7,1), (13,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (12,10)])

private theorem checkedcase21000 : certcase21000.check [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] [] = true := rfl

theorem case21000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))

  exact certcase21000.sound xs _ checkedcase21000 h

private def certcase21001 : Tree :=
  .split 7 36 (.split 14 49 (.close [(0,4), (1,8), (10,5), (18,4), (27,1)]) (.split 7 35 (.split 14 51 (.close [(0,4), (1,8), (12,5), (20,4), (29,1)]) (.split 12 121 (.close [(0,4), (13,5), (30,1)]) (.close [(0,4), (1,10), (2,5), (6,10), (7,10), (9,5), (10,10), (23,10), (25,10), (28,10), (30,4)]))) (.split 0 0 (.split 12 121 (.close [(0,4), (13,5), (30,1)]) (.split 0 (-1) (.close [(0,1), (14,1)]) (.split 14 50 (.witness [(7,36), (0,0), (14,50)]) (.close [(0,2), (2,2), (3,5), (4,5), (8,2), (9,2), (10,2), (11,1), (12,2), (21,1), (24,2), (27,2)])))) (.split 14 50 (.close [(0,4), (1,5), (4,8), (21,4), (30,1)]) (.split 0 1 (.split 12 122 (.close [(0,4), (3,5), (32,1)]) (.split 13 0 (.close [(0,4), (4,1), (14,1)]) (.split 14 51 (.witness [(7,36), (0,1), (14,51)]) (.close [(0,22), (2,36), (3,41), (10,20), (11,20), (12,2), (13,10), (14,20), (24,1), (26,18), (27,2), (28,1), (29,20), (33,17)])))) (.close [(0,7), (5,10), (7,4), (8,4), (10,2), (11,4), (16,4), (26,4), (30,4), (31,3)])))))) (.split 14 47 (.split 7 37 (.close [(0,8), (1,4), (11,5), (19,4), (28,1)]) (.split 7 38 (.split 0 1 (.split 14 46 (.split 0 0 (.close [(0,5), (4,10), (7,4), (9,4), (10,4), (11,2), (12,4), (16,4), (21,2), (27,4), (29,4), (32,1)]) (.close [(0,5), (1,4), (3,8), (23,4), (32,1)])) (.split 12 122 (.close [(0,2), (1,2), (4,5), (8,2), (9,2), (10,2), (11,1), (12,2), (21,1), (24,2), (27,2), (32,1)]) (.close [(0,4), (2,5), (4,1), (8,2), (9,2), (10,2), (11,1), (12,2), (17,2), (21,1), (27,2)]))) (.close [(0,5), (1,8), (3,4), (21,4), (30,1)])) (.close [(0,25), (4,8), (6,18), (7,18), (8,9), (9,18), (13,8), (15,10), (17,5), (18,4), (24,18), (25,5), (26,3), (29,7)]))) (.split 12 121 (.close [(0,4), (11,5), (28,1)]) (.split 0 2 (.split 0 0 (.close [(0,5), (2,4), (4,1), (6,2), (7,2), (8,2), (9,1), (10,2), (16,2), (18,1), (25,2)]) (.split 7 37 (.split 14 48 (.close [(0,4), (1,8), (2,5), (23,4), (32,1)]) (.split 14 49 (.split 0 1 (.split 12 122 (.close [(0,4), (5,5), (35,1)]) (.split 13 0 (.close [(0,4), (6,1), (17,1)]) (.split 6 191 (.split 4 12 (.close [(0,2), (1,2), (3,2), (4,1), (12,2), (16,2), (26,1)]) (.split 4 13 (.split 6 190 (.close [(0,2), (1,2), (5,2), (6,1), (14,2), (18,2), (28,1)]) (.close [(0,4), (2,4), (5,3), (6,8), (8,1), (16,4), (17,4), (19,2), (20,4), (26,3), (33,1), (35,4)])) (.close [(0,2), (4,4), (5,6), (13,1), (14,2), (15,2), (16,2), (17,2), (18,1), (19,2), (26,2), (34,2)]))) (.close [(0,4), (2,3), (3,4), (5,1), (14,4), (16,2), (17,4), (23,3), (30,1), (32,4), (34,4)])))) (.close [(0,5), (1,4), (3,8), (25,4), (34,1)])) (.split 12 123 (.split 0 1 (.close [(0,5), (2,4), (9,10), (11,4), (12,4), (13,4), (14,2), (15,4), (24,2), (27,4), (30,4), (35,1)]) (.close [(0,5), (1,4), (35,1)])) (.split 13 1 (.split 4 12 (.close [(0,2), (2,4), (7,3), (10,1), (13,2), (14,2), (15,1), (16,2), (22,2), (24,1), (31,2), (33,2)]) (.split 3 26 (.split 13 0 (.close [(0,4), (1,1), (14,1), (19,1)]) (.split 1 43 (.close [(0,2), (5,4), (10,8), (13,1), (14,2), (15,2), (16,2), (17,2), (18,1), (19,2), (27,1), (28,1), (34,2)]) (.split 4 14 (.split 0 1 (.close [(0,1), (4,1), (17,1)]) (.split 14 50 (.witness [(7,37), (0,2), (14,50)]) (.close [(0,4), (3,1), (5,1), (13,2), (16,9), (19,2), (20,2), (21,1), (22,2), (34,1), (35,1), (36,1), (37,2), (38,1)]))) (.close [(0,2), (6,4), (11,6), (14,1), (15,2), (16,2), (17,2), (18,2), (19,1), (20,2), (27,2), (35,2)])))) (.close [(0,2), (3,4), (8,3), (11,1), (14,2), (15,2), (16,1), (17,2), (22,2), (26,1), (32,2)]))) (.close [(0,4), (6,1), (17,1)]))))) (.split 12 123 (.close [(0,2), (1,5), (5,2), (8,2), (9,2), (10,2), (11,1), (12,2), (21,1), (24,2), (27,2), (32,1)]) (.split 13 1 (.split 7 38 (.split 0 1 (.close [(0,5), (3,4), (4,1), (11,2), (12,2), (13,2), (14,1), (15,2), (20,2), (24,1), (30,2)]) (.split 13 0 (.close [(0,4), (1,1), (17,1)]) (.split 14 48 (.witness [(7,38), (0,2), (14,48)]) (.close [(0,8), (5,4), (6,19), (8,10), (12,2), (14,6), (15,6), (16,3), (17,6), (26,2), (29,4), (31,2), (32,6), (33,2)])))) (.close [(0,19), (5,5), (7,8), (9,2), (11,6), (12,6), (13,3), (14,6), (23,2), (26,4), (28,2), (29,6), (30,2), (34,1)])) (.close [(0,4), (4,1), (15,1)]))))) (.split 7 37 (.close [(0,9), (1,12), (5,2), (7,6), (8,2), (9,3), (10,6), (16,4), (17,2), (25,6), (26,2), (28,4), (30,4)]) (.close [(0,3), (1,5), (5,2), (7,6), (8,6), (9,3), (10,6), (16,4), (17,2), (18,2), (25,6), (26,2), (30,3)])))))

private theorem checkedcase21001 : certcase21001.check [a0, a15, a34, a2, a3, a46, a5, a29, a16, a6, a17, a26, a12, a31, a8, a39, a18, a19, a20, a21, a35, a37, a36, a23, a24, a13] profiles = true := rfl

theorem case21001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a34, a2, a3, a46, a5, a29, a16, a6, a17, a26, a12, a31, a8, a39, a18, a19, a20, a21, a35, a37, a36, a23, a24, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a29_valid hgu) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a39_valid hcopyR4) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a21_valid hvc9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a23_valid hca) (Valid.cons (a24_valid hcc) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))))))))))

  exact certcase21001.soundWith xs _ checkedcase21001 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase21010 : Tree :=
  .split 7 39 (.split 0 1 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (14,10)]) (.close [(0,13), (1,16), (7,1), (13,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (12,10)])

private theorem checkedcase21010 : certcase21010.check [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] [] = true := rfl

theorem case21010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))

  exact certcase21010.sound xs _ checkedcase21010 h

private def certcase21011 : Tree :=
  .split 7 37 (.split 0 0 (.split 7 36 (.split 14 49 (.close [(0,4), (1,8), (10,5), (17,4), (24,1)]) (.close [(0,12), (5,16), (6,16), (7,16), (8,8), (9,16), (10,13), (12,16), (14,2), (19,6), (20,16), (23,8), (24,9)])) (.split 14 47 (.close [(0,4), (3,8), (10,5), (17,4), (24,1)]) (.split 12 121 (.close [(0,4), (11,5), (25,1)]) (.close [(0,18), (3,19), (6,8), (7,8), (8,8), (9,4), (10,8), (13,2), (14,6), (15,1), (16,3), (21,8), (24,1)])))) (.split 14 48 (.close [(0,4), (1,5), (2,8), (16,4), (23,1)]) (.close [(0,12), (1,13), (4,16), (5,16), (6,16), (7,8), (8,16), (11,4), (13,8), (17,12), (19,16), (22,8), (23,9)]))) (.split 14 46 (.split 0 0 (.close [(0,5), (2,10), (3,4), (5,4), (6,4), (7,2), (8,4), (10,4), (15,2), (19,4), (21,4), (23,1)]) (.split 7 38 (.close [(0,8), (1,5), (2,4), (17,4), (24,1)]) (.close [(0,25), (4,8), (6,18), (7,18), (8,9), (9,18), (11,8), (12,10), (16,9), (20,18), (21,5), (22,3), (24,7)]))) (.split 0 1 (.split 12 122 (.close [(0,2), (2,2), (3,5), (5,2), (6,2), (7,2), (8,1), (9,2), (16,1), (18,2), (20,2), (24,1)]) (.close [(0,4), (1,5), (3,1), (5,2), (6,2), (7,2), (8,1), (9,2), (12,2), (16,1), (20,2)])) (.split 7 38 (.close [(0,6), (1,7), (5,4), (6,4), (7,4), (8,2), (9,4), (12,4), (14,2), (20,4), (23,2), (24,3)]) (.close [(0,71), (2,48), (4,10), (6,30), (7,30), (8,15), (9,30), (12,12), (18,8), (19,20), (20,30), (21,10), (23,10), (24,8)]))))

private theorem checkedcase21011 : certcase21011.check [a0, a15, a34, a2, a3, a46, a16, a6, a17, a26, a12, a31, a8, a18, a19, a21, a35, a37, a36, a25, a13] [] = true := rfl

theorem case21011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a34, a2, a3, a46, a16, a6, a17, a26, a12, a31, a8, a18, a19, a21, a35, a37, a36, a25, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))))))))))

  exact certcase21011.sound xs _ checkedcase21011 h

private def certcase21100 : Tree :=
  .split 7 39 (.split 0 1 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (14,10)]) (.close [(0,13), (1,16), (7,1), (13,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (12,10)])

private theorem checkedcase21100 : certcase21100.check [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] [] = true := rfl

theorem case21100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))

  exact certcase21100.sound xs _ checkedcase21100 h

private def certcase21101 : Tree :=
  .split 7 37 (.split 0 0 (.split 7 36 (.split 14 49 (.close [(0,4), (1,8), (10,5), (17,4), (25,1)]) (.close [(0,12), (5,16), (6,16), (7,16), (8,8), (9,16), (10,13), (12,8), (13,8), (14,2), (20,6), (21,16), (24,8), (25,9)])) (.split 14 47 (.close [(0,4), (3,8), (10,5), (17,4), (25,1)]) (.split 12 121 (.close [(0,4), (11,5), (26,1)]) (.close [(0,18), (3,19), (6,8), (7,8), (8,8), (9,4), (10,8), (13,1), (14,7), (15,1), (16,3), (22,8), (25,1)])))) (.split 14 48 (.close [(0,4), (1,5), (2,8), (16,4), (24,1)]) (.close [(0,12), (1,13), (4,16), (5,16), (6,16), (7,8), (8,16), (11,4), (13,8), (17,4), (18,8), (20,16), (23,8), (24,9)]))) (.split 7 38 (.split 0 0 (.close [(0,5), (2,10), (3,4), (5,4), (6,4), (7,2), (8,4), (10,4), (15,2), (20,4), (22,4), (24,1)]) (.split 14 46 (.close [(0,4), (1,5), (2,8), (17,4), (25,1)]) (.split 0 1 (.split 12 122 (.close [(0,4), (3,5), (27,1)]) (.close [(0,4), (1,5), (5,1), (7,2), (8,2), (9,2), (10,1), (11,2), (14,2), (18,1), (23,2)])) (.close [(0,7), (3,6), (6,4), (7,4), (8,4), (9,2), (10,4), (13,2), (14,2), (15,2), (22,4), (25,2), (26,3)])))) (.close [(0,25), (2,8), (4,18), (5,18), (6,9), (7,18), (9,8), (11,10), (13,5), (14,4), (19,18), (20,5), (21,3), (23,7)]))

private theorem checkedcase21101 : certcase21101.check [a0, a15, a34, a2, a3, a46, a16, a6, a17, a26, a12, a31, a8, a18, a19, a20, a21, a35, a37, a36, a27, a13] [] = true := rfl

theorem case21101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a34, a2, a3, a46, a16, a6, a17, a26, a12, a31, a8, a18, a19, a20, a21, a35, a37, a36, a27, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a21_valid hvc9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a27_valid hcb) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))))))))

  exact certcase21101.sound xs _ checkedcase21101 h

private def certcase21110 : Tree :=
  .split 7 39 (.split 0 1 (.close [(0,5), (2,4), (3,4), (4,4), (5,2), (6,4), (7,1), (8,4), (9,4), (10,2), (11,4), (12,4), (14,10)]) (.close [(0,13), (1,16), (7,1), (13,4)])) (.close [(0,25), (1,26), (2,26), (3,26), (4,13), (5,26), (6,9), (7,26), (8,26), (9,13), (10,26), (11,26), (12,10)])

private theorem checkedcase21110 : certcase21110.check [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] [] = true := rfl

theorem case21110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a34, a2, a3, a46, a5, a6, a7, a8, a35, a36, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a8_valid hl9) (Valid.cons (a35_valid hqb) (Valid.cons (a36_valid hqfinal) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))

  exact certcase21110.sound xs _ checkedcase21110 h

private def certcase21111 : Tree :=
  .split 7 37 (.split 0 0 (.split 7 36 (.split 14 49 (.close [(0,4), (1,8), (10,5), (17,4), (24,1)]) (.close [(0,12), (5,16), (6,16), (7,16), (8,8), (9,16), (10,13), (12,16), (14,2), (19,6), (20,16), (23,8), (24,9)])) (.split 14 47 (.close [(0,4), (3,8), (10,5), (17,4), (24,1)]) (.split 12 121 (.close [(0,4), (11,5), (25,1)]) (.close [(0,18), (3,19), (6,8), (7,8), (8,8), (9,4), (10,8), (13,2), (14,6), (15,1), (16,3), (21,8), (24,1)])))) (.split 14 48 (.close [(0,4), (1,5), (2,8), (16,4), (23,1)]) (.close [(0,12), (1,13), (4,16), (5,16), (6,16), (7,8), (8,16), (11,4), (13,8), (17,12), (19,16), (22,8), (23,9)]))) (.split 14 46 (.split 0 0 (.close [(0,5), (2,10), (3,4), (5,4), (6,4), (7,2), (8,4), (10,4), (15,2), (19,4), (21,4), (23,1)]) (.split 7 38 (.close [(0,8), (1,5), (2,4), (17,4), (24,1)]) (.close [(0,25), (4,8), (6,18), (7,18), (8,9), (9,18), (11,8), (12,10), (16,9), (20,18), (21,5), (22,3), (24,7)]))) (.split 0 1 (.split 12 122 (.close [(0,2), (2,2), (3,5), (5,2), (6,2), (7,2), (8,1), (9,2), (16,1), (18,2), (20,2), (24,1)]) (.close [(0,4), (1,5), (3,1), (5,2), (6,2), (7,2), (8,1), (9,2), (12,2), (16,1), (20,2)])) (.split 7 38 (.close [(0,6), (1,7), (5,4), (6,4), (7,4), (8,2), (9,4), (12,4), (14,2), (20,4), (23,2), (24,3)]) (.close [(0,71), (2,48), (4,10), (6,30), (7,30), (8,15), (9,30), (12,12), (18,8), (19,20), (20,30), (21,10), (23,10), (24,8)]))))

private theorem checkedcase21111 : certcase21111.check [a0, a15, a34, a2, a3, a46, a16, a6, a17, a26, a12, a31, a8, a18, a19, a21, a35, a37, a36, a25, a13] [] = true := rfl

theorem case21111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a34, a2, a3, a46, a16, a6, a17, a26, a12, a31, a8, a18, a19, a21, a35, a37, a36, a25, a13] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a6_valid zd) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a35_valid hqb) (Valid.cons (a37_valid hqov) (Valid.cons (a36_valid hqfinal) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))))))))))

  exact certcase21111.sound xs _ checkedcase21111 h

end Matmul4x4.Proofs.FiveFamilyCounts
