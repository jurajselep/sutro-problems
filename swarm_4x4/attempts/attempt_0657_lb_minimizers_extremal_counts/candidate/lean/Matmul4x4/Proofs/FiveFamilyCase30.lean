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


private def certcase30000 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 0 1 (.close [(0,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (15,2), (20,4), (21,10)]) (.split 14 42 (.close [(0,20), (1,5), (5,16), (6,16), (8,16), (9,16), (10,16), (11,8), (12,16), (13,9), (14,16), (15,36), (16,8), (18,20), (21,16)]) (.split 12 122 (.close [(0,4), (2,5), (14,1), (16,4)]) (.split 13 0 (.close [(0,4), (3,1), (15,1)]) (.split 7 39 (.close [(0,1), (25,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,5), (3,2), (7,3), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (21,1), (25,2), (26,2)])) (.close [(0,5), (2,2), (4,2), (6,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (21,1), (23,2), (25,2)]))))))) (.split 7 40 (.close [(0,16), (1,13), (12,1), (22,4)]) (.close [(0,10), (2,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (15,2), (20,4)]))) (.close [(0,13), (1,16), (10,1), (20,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (8,78), (9,23), (10,78), (11,78), (12,26), (13,13), (19,14)])

private theorem checkedcase30000 : certcase30000.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))))))))

  exact certcase30000.soundWith xs _ checkedcase30000 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30001 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30001 : certcase30001.check [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30001.sound xs _ checkedcase30001 h

private def certcase30010 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 14 42 (.split 0 1 (.close [(0,5), (5,4), (6,4), (8,4), (9,4), (10,4), (11,2), (12,4), (13,1), (14,4), (15,4), (16,2), (21,4), (22,10)]) (.close [(0,5), (1,20), (5,16), (6,16), (8,16), (9,16), (10,16), (11,8), (12,16), (13,9), (14,16), (15,36), (16,8), (18,20), (21,16)])) (.split 0 1 (.close [(0,5), (1,4), (6,4), (8,4), (10,4), (11,2), (12,4), (13,1), (15,4), (17,2), (19,4), (21,4), (22,10)]) (.split 12 122 (.close [(0,4), (1,5), (14,1), (16,4)]) (.split 13 0 (.close [(0,4), (2,1), (15,1)]) (.split 7 39 (.close [(0,1), (25,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,5), (3,2), (7,3), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (21,1), (25,2), (26,2)])) (.close [(0,5), (2,2), (5,2), (6,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (21,1), (23,2), (25,2)]))))))) (.split 7 40 (.close [(0,16), (1,13), (12,1), (22,4)]) (.close [(0,10), (2,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (15,2), (20,4)]))) (.close [(0,13), (1,16), (10,1), (20,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (8,78), (9,23), (10,78), (11,78), (12,26), (13,13), (19,14)])

private theorem checkedcase30010 : certcase30010.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))))))))

  exact certcase30010.soundWith xs _ checkedcase30010 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30011 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30011 : certcase30011.check [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30011.sound xs _ checkedcase30011 h

private def certcase30100 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 14 42 (.split 0 1 (.close [(0,5), (5,4), (6,4), (8,4), (9,4), (10,4), (11,2), (12,4), (13,1), (14,4), (15,4), (16,2), (21,4), (22,10)]) (.close [(0,5), (1,20), (5,16), (6,16), (8,16), (9,16), (10,16), (11,8), (12,16), (13,9), (14,16), (15,36), (16,8), (18,20), (21,16)])) (.split 0 1 (.close [(0,5), (1,4), (6,4), (8,4), (10,4), (11,2), (12,4), (13,1), (15,4), (17,2), (19,4), (21,4), (22,10)]) (.split 12 122 (.close [(0,4), (1,5), (14,1), (16,4)]) (.split 13 0 (.close [(0,4), (2,1), (15,1)]) (.split 7 39 (.close [(0,1), (25,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (2,5), (3,2), (7,3), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (21,1), (25,2), (26,2)])) (.close [(0,5), (2,2), (5,2), (6,3), (10,2), (12,2), (14,2), (15,1), (16,2), (19,2), (21,1), (23,2), (25,2)]))))))) (.split 7 40 (.close [(0,16), (1,13), (12,1), (22,4)]) (.close [(0,10), (2,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (15,2), (20,4)]))) (.close [(0,13), (1,16), (10,1), (20,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (8,78), (9,23), (10,78), (11,78), (12,26), (13,13), (19,14)])

private theorem checkedcase30100 : certcase30100.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))))))))

  exact certcase30100.soundWith xs _ checkedcase30100 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30101 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30101 : certcase30101.check [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30101.sound xs _ checkedcase30101 h

private def certcase30110 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 14 42 (.split 0 1 (.close [(0,5), (5,4), (6,4), (8,4), (9,4), (10,4), (11,2), (12,4), (13,1), (14,4), (15,4), (18,2), (23,4), (24,10)]) (.close [(0,5), (1,20), (5,16), (6,16), (8,16), (9,16), (10,16), (11,8), (12,16), (13,9), (14,16), (15,36), (18,8), (20,20), (23,16)])) (.split 12 122 (.split 0 1 (.close [(0,5), (2,4), (7,4), (9,4), (11,4), (12,2), (13,4), (14,1), (16,4), (20,2), (22,4), (24,4), (25,10)]) (.close [(0,5), (1,4), (14,1), (16,4)])) (.split 13 0 (.close [(0,20), (1,4), (7,2), (9,2), (11,2), (12,1), (13,2), (14,5), (18,2), (19,1), (24,2), (25,1)]) (.split 7 39 (.close [(0,1), (26,1)]) (.split 7 40 (.split 0 1 (.close [(0,5), (2,1), (4,4), (10,2), (12,2), (14,2), (15,1), (16,2), (20,2), (23,1), (27,2)]) (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.close [(0,2), (3,5), (4,2), (7,3), (11,2), (13,2), (15,2), (16,1), (17,2), (20,2), (23,1), (27,2), (28,2)]))) (.close [(0,5), (3,2), (4,2), (5,5), (9,2), (11,2), (13,2), (14,1), (15,2), (22,1), (24,2), (26,2)])))))) (.split 7 40 (.close [(0,16), (1,13), (12,1), (24,4)]) (.close [(0,10), (2,5), (4,4), (5,4), (7,4), (8,4), (9,4), (10,2), (11,4), (12,1), (13,4), (14,4), (17,2), (22,4)]))) (.close [(0,13), (1,16), (10,1), (22,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (8,78), (9,23), (10,78), (11,78), (14,26), (15,13), (21,14)])

private theorem checkedcase30110 : certcase30110.check [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a26, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a46, a5, a6, a7, a17, a26, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))))))))))

  exact certcase30110.soundWith xs _ checkedcase30110 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30111 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30111 : certcase30111.check [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a46, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a46_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30111.sound xs _ checkedcase30111 h

end Matmul4x4.Proofs.FiveFamilyCounts
