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


private def certcase31000 : Tree :=
  .split 0 1 (.split 7 39 (.split 0 0 (.close [(0,5), (4,2), (6,2), (8,2), (9,1), (10,2), (14,2), (16,1), (20,2), (21,4), (23,1)]) (.split 14 43 (.close [(0,4), (1,5), (2,8), (12,1), (14,4), (18,4)]) (.split 12 121 (.close [(0,4), (2,5), (13,1), (15,4)]) (.split 13 0 (.close [(0,4), (3,1), (14,1)]) (.split 6 194 (.close [(0,8), (1,18), (2,5), (7,8), (8,8), (10,8), (12,16), (13,4), (14,8), (16,8), (17,11), (19,4), (20,4), (24,8), (26,7)]) (.split 4 9 (.split 6 195 (.close [(0,6), (1,6), (3,1), (4,6), (14,6), (21,3), (28,1), (29,2)]) (.close [(0,12), (3,4), (4,1), (5,11), (10,12), (12,12), (13,12), (15,6), (16,12), (20,1), (24,11), (26,12), (28,4)])) (.close [(0,8), (1,8), (2,3), (4,8), (7,7), (9,8), (11,8), (14,4), (15,8), (24,8), (25,8), (27,3)]))))))) (.close [(0,10), (1,5), (2,4), (3,4), (5,4), (6,4), (7,4), (8,2), (9,4), (10,1), (11,4), (12,4), (14,2), (19,4)])) (.split 7 41 (.split 0 3 (.split 7 39 (.close [(0,16), (3,13), (12,1), (23,4)]) (.split 0 2 (.split 14 42 (.close [(0,20), (5,5), (6,16), (7,16), (9,16), (10,16), (11,16), (12,8), (13,16), (14,9), (15,16), (16,36), (18,8), (20,20), (23,16)]) (.split 12 122 (.close [(0,4), (6,5), (15,1), (17,4)]) (.split 13 0 (.close [(0,4), (7,1), (16,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,2), (5,3), (6,5), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (22,1), (26,2), (27,2)])) (.close [(0,5), (1,2), (3,2), (4,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (22,1), (24,2), (26,2)]))))) (.split 7 40 (.close [(0,16), (1,13), (14,1), (25,4)]) (.close [(0,10), (3,5), (6,4), (7,4), (9,4), (10,4), (11,4), (12,2), (13,4), (14,1), (15,4), (16,4), (18,2), (23,4)])))) (.close [(0,13), (1,16), (11,1), (22,4)])) (.close [(0,139), (2,78), (4,26), (5,78), (6,52), (7,78), (8,39), (9,78), (10,23), (11,78), (12,78), (14,26), (15,13), (21,14)]))

private theorem checkedcase31000 : certcase31000.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] profiles = true := rfl

theorem case31000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a38_valid hp1) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))))))))))

  exact certcase31000.soundWith xs _ checkedcase31000 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase31001 : Tree :=
  .split 0 0 (.split 7 36 (.split 7 35 (.close [(0,10), (3,4), (4,4), (6,2), (7,4), (8,7), (9,4), (16,4), (18,4), (19,3)]) (.split 14 49 (.close [(0,4), (2,8), (9,5), (14,4), (20,1)]) (.close [(0,4), (1,10), (3,5), (4,4), (5,4), (6,4), (7,2), (8,4), (12,2), (16,4), (17,4), (20,1)]))) (.split 14 47 (.close [(0,4), (3,16), (4,16), (5,16), (6,8), (7,16), (8,5), (9,16), (12,8), (13,4), (16,16), (19,9)]) (.close [(0,4), (1,10), (2,5), (3,4), (4,4), (5,4), (6,2), (7,4), (12,2), (14,4), (16,4), (19,1)]))) (.split 14 48 (.close [(0,4), (1,5), (2,16), (3,16), (4,16), (5,8), (6,16), (8,16), (11,8), (12,4), (15,16), (18,9)]) (.split 0 1 (.split 7 36 (.split 14 50 (.close [(0,4), (1,8), (4,5), (15,4), (21,1)]) (.split 12 122 (.close [(0,4), (5,5), (22,1)]) (.close [(0,4), (1,2), (2,1), (3,4), (6,2), (7,2), (9,1), (10,2), (17,2), (19,2), (21,2)]))) (.close [(0,10), (1,5), (2,4), (4,4), (5,4), (6,4), (7,2), (8,4), (12,2), (16,4), (17,4), (20,1)])) (.split 14 49 (.close [(0,4), (1,5), (4,16), (5,16), (6,16), (7,8), (8,16), (10,16), (13,8), (14,4), (17,16), (20,9)]) (.split 0 2 (.split 7 36 (.close [(0,10), (3,7), (6,4), (7,4), (9,2), (10,4), (13,4), (19,4), (20,4), (22,3)]) (.close [(0,10), (1,5), (2,4), (6,4), (7,4), (8,4), (9,2), (10,4), (15,2), (17,4), (19,4), (22,1)])) (.close [(0,7), (5,24), (6,24), (7,20), (8,12), (9,24), (11,24), (14,10), (18,24), (20,4), (21,13)])))))

private theorem checkedcase31001 : certcase31001.check [a15, a34, a2, a3, a46, a16, a17, a26, a31, a8, a18, a19, a20, a44, a23, a24, a13] [] = true := rfl

theorem case31001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a16, a17, a26, a31, a8, a18, a19, a20, a44, a23, a24, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a23_valid hca) (Valid.cons (a24_valid hcc) (Valid.cons (a13_valid surplus) (valid_nil xs))))))))))))))))))

  exact certcase31001.sound xs _ checkedcase31001 h

private def certcase31010 : Tree :=
  .split 0 1 (.split 0 0 (.close [(0,5), (3,2), (5,2), (7,2), (8,1), (9,2), (13,2), (15,1), (19,2), (20,4), (22,1)]) (.split 14 43 (.split 7 39 (.close [(0,8), (1,4), (2,5), (12,1), (14,4), (18,4)]) (.close [(0,10), (3,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (16,2), (21,4)])) (.split 12 121 (.close [(0,4), (2,5), (12,1), (14,4)]) (.split 13 0 (.close [(0,4), (3,1), (13,1)]) (.split 6 194 (.close [(0,8), (1,18), (2,5), (6,8), (7,8), (9,8), (11,16), (12,4), (13,8), (15,8), (16,11), (18,4), (19,4), (23,8), (25,7)]) (.split 4 9 (.split 6 195 (.close [(0,6), (1,6), (3,1), (4,6), (13,6), (20,3), (27,1), (28,2)]) (.close [(0,12), (3,4), (4,1), (5,11), (9,12), (11,12), (12,12), (14,6), (15,12), (19,1), (23,11), (25,12), (27,4)])) (.close [(0,8), (1,8), (2,3), (4,8), (6,7), (8,8), (10,8), (13,4), (14,8), (23,8), (24,8), (26,3)]))))))) (.split 7 41 (.split 0 3 (.split 7 39 (.close [(0,16), (3,13), (12,1), (23,4)]) (.split 0 2 (.split 14 42 (.close [(0,20), (5,5), (6,16), (7,16), (9,16), (10,16), (11,16), (12,8), (13,16), (14,9), (15,16), (16,36), (18,8), (20,20), (23,16)]) (.split 12 122 (.close [(0,4), (6,5), (15,1), (17,4)]) (.split 13 0 (.close [(0,4), (7,1), (16,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,2), (5,3), (6,5), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (22,1), (26,2), (27,2)])) (.close [(0,5), (1,2), (3,2), (4,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (22,1), (24,2), (26,2)]))))) (.split 7 40 (.close [(0,16), (1,13), (14,1), (25,4)]) (.close [(0,10), (3,5), (6,4), (7,4), (9,4), (10,4), (11,4), (12,2), (13,4), (14,1), (15,4), (16,4), (18,2), (23,4)])))) (.close [(0,13), (1,16), (11,1), (22,4)])) (.close [(0,139), (2,78), (4,26), (5,78), (6,52), (7,78), (8,39), (9,78), (10,23), (11,78), (12,78), (14,26), (15,13), (21,14)]))

private theorem checkedcase31010 : certcase31010.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] profiles = true := rfl

theorem case31010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a38_valid hp1) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))))))))))

  exact certcase31010.soundWith xs _ checkedcase31010 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase31011 : Tree :=
  .split 14 47 (.close [(0,4), (1,16), (2,16), (3,16), (4,8), (5,16), (6,5), (8,16), (10,8), (11,4), (14,16), (16,9)]) (.split 7 36 (.close [(0,6), (2,4), (3,4), (4,4), (5,2), (6,4), (7,7), (8,4), (10,2), (15,4), (16,2), (17,3)]) (.close [(0,13), (1,14), (2,10), (3,10), (4,10), (5,5), (6,10), (8,6), (13,4), (14,5), (15,10), (16,5), (17,4)]))

private theorem checkedcase31011 : certcase31011.check [a15, a34, a2, a3, a46, a16, a17, a26, a12, a31, a18, a19, a21, a44, a25, a13] [] = true := rfl

theorem case31011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a16, a17, a26, a12, a31, a18, a19, a21, a44, a25, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a44_valid hqa) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))

  exact certcase31011.sound xs _ checkedcase31011 h

private def certcase31100 : Tree :=
  .split 0 1 (.split 0 0 (.close [(0,5), (3,2), (5,2), (7,2), (8,1), (9,2), (13,2), (15,1), (19,2), (20,4), (22,1)]) (.split 14 43 (.split 7 39 (.close [(0,8), (1,4), (2,5), (12,1), (14,4), (18,4)]) (.close [(0,10), (3,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (16,2), (21,4)])) (.split 12 121 (.close [(0,4), (2,5), (12,1), (14,4)]) (.split 13 0 (.close [(0,4), (3,1), (13,1)]) (.split 6 194 (.close [(0,8), (1,18), (2,5), (6,8), (7,8), (9,8), (11,16), (12,4), (13,8), (15,8), (16,11), (18,4), (19,4), (23,8), (25,7)]) (.split 4 9 (.split 6 195 (.close [(0,6), (1,6), (3,1), (4,6), (13,6), (20,3), (27,1), (28,2)]) (.close [(0,12), (3,4), (4,1), (5,11), (9,12), (11,12), (12,12), (14,6), (15,12), (19,1), (23,11), (25,12), (27,4)])) (.close [(0,8), (1,8), (2,3), (4,8), (6,7), (8,8), (10,8), (13,4), (14,8), (23,8), (24,8), (26,3)]))))))) (.split 7 41 (.split 0 3 (.split 7 39 (.close [(0,16), (3,13), (12,1), (23,4)]) (.split 0 2 (.split 14 42 (.close [(0,20), (5,5), (6,16), (7,16), (9,16), (10,16), (11,16), (12,8), (13,16), (14,9), (15,16), (16,36), (18,8), (20,20), (23,16)]) (.split 12 122 (.close [(0,4), (6,5), (15,1), (17,4)]) (.split 13 0 (.close [(0,4), (7,1), (16,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,2), (5,3), (6,5), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (22,1), (26,2), (27,2)])) (.close [(0,5), (1,2), (3,2), (4,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (22,1), (24,2), (26,2)]))))) (.split 7 40 (.close [(0,16), (1,13), (14,1), (25,4)]) (.close [(0,10), (3,5), (6,4), (7,4), (9,4), (10,4), (11,4), (12,2), (13,4), (14,1), (15,4), (16,4), (18,2), (23,4)])))) (.close [(0,13), (1,16), (11,1), (22,4)])) (.close [(0,139), (2,78), (4,26), (5,78), (6,52), (7,78), (8,39), (9,78), (10,23), (11,78), (12,78), (14,26), (15,13), (21,14)]))

private theorem checkedcase31100 : certcase31100.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] profiles = true := rfl

theorem case31100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a38_valid hp1) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))))))))))

  exact certcase31100.soundWith xs _ checkedcase31100 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase31101 : Tree :=
  .split 14 47 (.close [(0,4), (1,16), (2,16), (3,16), (4,8), (5,16), (6,5), (8,16), (10,8), (11,4), (14,16), (16,9)]) (.split 7 36 (.close [(0,6), (2,4), (3,4), (4,4), (5,2), (6,4), (7,7), (8,2), (9,2), (10,2), (15,4), (16,2), (17,3)]) (.close [(0,13), (1,14), (2,10), (3,10), (4,10), (5,5), (6,10), (8,1), (9,5), (13,4), (14,5), (15,10), (16,5), (17,4)]))

private theorem checkedcase31101 : certcase31101.check [a15, a34, a2, a3, a46, a16, a17, a26, a12, a31, a18, a19, a21, a44, a27, a13] [] = true := rfl

theorem case31101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a16, a17, a26, a12, a31, a18, a19, a21, a44, a27, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a44_valid hqa) (Valid.cons (a27_valid hcb) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))

  exact certcase31101.sound xs _ checkedcase31101 h

private def certcase31110 : Tree :=
  .split 0 1 (.split 0 0 (.close [(0,5), (3,2), (5,2), (7,2), (8,1), (9,2), (13,2), (15,1), (19,2), (20,4), (22,1)]) (.split 14 43 (.split 7 39 (.close [(0,8), (1,4), (2,5), (12,1), (14,4), (18,4)]) (.close [(0,10), (3,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (16,2), (21,4)])) (.split 12 121 (.close [(0,4), (2,5), (12,1), (14,4)]) (.split 13 0 (.close [(0,4), (3,1), (13,1)]) (.split 6 194 (.close [(0,8), (1,18), (2,5), (6,8), (7,8), (9,8), (11,16), (12,4), (13,8), (15,8), (16,11), (18,4), (19,4), (23,8), (25,7)]) (.split 4 9 (.split 6 195 (.close [(0,6), (1,6), (3,1), (4,6), (13,6), (20,3), (27,1), (28,2)]) (.close [(0,12), (3,4), (4,1), (5,11), (9,12), (11,12), (12,12), (14,6), (15,12), (19,1), (23,11), (25,12), (27,4)])) (.close [(0,8), (1,8), (2,3), (4,8), (6,7), (8,8), (10,8), (13,4), (14,8), (23,8), (24,8), (26,3)]))))))) (.split 7 41 (.split 0 3 (.split 7 39 (.close [(0,16), (3,13), (12,1), (23,4)]) (.split 0 2 (.split 14 42 (.close [(0,20), (5,5), (6,16), (7,16), (9,16), (10,16), (11,16), (12,8), (13,16), (14,9), (15,16), (16,36), (18,8), (20,20), (23,16)]) (.split 12 122 (.close [(0,4), (6,5), (15,1), (17,4)]) (.split 13 0 (.close [(0,4), (7,1), (16,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,2), (5,3), (6,5), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (22,1), (26,2), (27,2)])) (.close [(0,5), (1,2), (3,2), (4,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (22,1), (24,2), (26,2)]))))) (.split 7 40 (.close [(0,16), (1,13), (14,1), (25,4)]) (.close [(0,10), (3,5), (6,4), (7,4), (9,4), (10,4), (11,4), (12,2), (13,4), (14,1), (15,4), (16,4), (18,2), (23,4)])))) (.close [(0,13), (1,16), (11,1), (22,4)])) (.close [(0,139), (2,78), (4,26), (5,78), (6,52), (7,78), (8,39), (9,78), (10,23), (11,78), (12,78), (14,26), (15,13), (21,14)]))

private theorem checkedcase31110 : certcase31110.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] profiles = true := rfl

theorem case31110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a38, a11, a14] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a38_valid hp1) (Valid.cons (a11_valid outside) (Valid.cons (a14_valid large) (valid_nil xs))))))))))))))))))))))

  exact certcase31110.soundWith xs _ checkedcase31110 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase31111 : Tree :=
  .split 14 47 (.close [(0,4), (1,16), (2,16), (3,16), (4,8), (5,16), (6,5), (8,16), (10,8), (11,4), (14,16), (16,9)]) (.split 7 36 (.close [(0,6), (2,4), (3,4), (4,4), (5,2), (6,4), (7,7), (8,4), (10,2), (15,4), (16,2), (17,3)]) (.close [(0,13), (1,14), (2,10), (3,10), (4,10), (5,5), (6,10), (8,6), (13,4), (14,5), (15,10), (16,5), (17,4)]))

private theorem checkedcase31111 : certcase31111.check [a15, a34, a2, a3, a46, a16, a17, a26, a12, a31, a18, a19, a21, a44, a25, a13] [] = true := rfl

theorem case31111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a16, a17, a26, a12, a31, a18, a19, a21, a44, a25, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a16_valid zc) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a12_valid hm9) (Valid.cons (a31_valid hl4) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a21_valid hvc9) (Valid.cons (a44_valid hqa) (Valid.cons (a25_valid hcd) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))))))))

  exact certcase31111.sound xs _ checkedcase31111 h

end Matmul4x4.Proofs.FiveFamilyCounts
