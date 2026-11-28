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


private def certcase30000 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 0 0 (.close [(0,4), (4,2), (5,2), (7,2), (8,2), (9,2), (10,1), (11,1), (12,2), (14,2), (22,2), (23,5)]) (.split 14 41 (.close [(0,20), (1,5), (5,16), (6,16), (8,16), (9,16), (10,16), (11,8), (13,16), (14,9), (15,16), (16,36), (18,8), (20,20), (23,16)]) (.split 0 1 (.split 12 121 (.close [(0,4), (3,5), (16,1), (18,4)]) (.close [(0,2), (1,5), (7,2), (8,2), (10,2), (11,2), (12,2), (13,1), (15,2), (17,2), (20,1), (25,2), (26,5)])) (.split 7 40 (.split 14 42 (.close [(0,4), (1,8), (2,5), (17,1), (19,4), (23,4)]) (.split 12 122 (.close [(0,4), (3,5), (18,1), (20,4)]) (.split 13 0 (.close [(0,4), (4,1), (19,1)]) (.split 7 39 (.close [(0,1), (30,1)]) (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.split 14 44 (.witness [(7,40), (0,2), (14,44)]) (.close [(0,2), (2,5), (3,2), (10,3), (14,2), (16,2), (18,2), (19,1), (21,2), (24,2), (26,1), (30,2), (31,2)]))))))) (.close [(0,10), (4,5), (7,4), (8,4), (10,4), (11,4), (12,4), (13,2), (15,4), (16,1), (17,4), (18,4), (20,2), (25,4)]))))) (.split 7 40 (.close [(0,16), (1,13), (13,1), (24,4)]) (.split 14 41 (.close [(0,4), (2,5), (4,8), (14,1), (16,4), (20,4)]) (.split 12 123 (.close [(0,4), (3,5), (15,1), (17,4)]) (.split 13 0 (.close [(0,4), (4,1), (16,1)]) (.split 6 196 (.close [(0,2), (1,4), (4,7), (6,4), (8,2), (9,2), (11,2), (13,4), (14,1), (16,2), (18,2), (19,4), (21,1), (22,1), (26,2)]) (.split 4 10 (.split 6 197 (.close [(0,2), (1,2), (3,1), (4,1), (6,2), (15,2), (21,1), (23,1)]) (.close [(0,4), (3,3), (5,1), (8,1), (11,4), (13,4), (14,4), (16,2), (18,4), (21,3), (22,3), (26,1), (28,4)])) (.close [(0,2), (1,2), (5,3), (7,4), (9,2), (10,2), (12,2), (13,2), (15,1), (17,2), (19,2), (27,2)])))))))) (.close [(0,13), (1,16), (11,1), (22,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (9,78), (10,23), (11,78), (12,78), (14,26), (15,13), (21,14)])

private theorem checkedcase30000 : certcase30000.check [a0, a15, a41, a34, a42, a2, a3, a43, a4, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a43, a4, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a43_valid hhall) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs))))))))))))))))))))))

  exact certcase30000.soundWith xs _ checkedcase30000 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30001 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30001 : certcase30001.check [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30001.sound xs _ checkedcase30001 h

private def certcase30010 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 14 42 (.split 0 0 (.close [(0,4), (5,2), (6,2), (8,2), (9,2), (10,2), (11,1), (12,1), (14,2), (16,2), (24,2), (25,5)]) (.split 0 1 (.split 14 41 (.close [(0,20), (2,5), (7,16), (8,16), (10,16), (11,16), (12,16), (13,8), (16,16), (17,9), (18,16), (19,36), (21,8), (23,20), (26,16)]) (.split 12 121 (.close [(0,4), (3,5), (18,1), (20,4)]) (.close [(0,2), (2,5), (8,2), (9,2), (11,2), (12,2), (13,2), (14,1), (17,2), (19,2), (22,1), (27,2), (28,5)]))) (.split 7 40 (.close [(0,8), (1,5), (3,4), (17,1), (19,4), (23,4)]) (.close [(0,10), (4,5), (7,4), (8,4), (10,4), (11,4), (12,4), (13,2), (16,4), (17,1), (18,4), (19,4), (21,2), (26,4)])))) (.split 0 0 (.close [(0,4), (1,2), (6,2), (8,2), (10,2), (11,1), (13,1), (14,2), (22,2), (24,2), (25,5)]) (.split 12 121 (.close [(0,4), (1,5), (16,1), (18,4)]) (.split 0 1 (.close [(0,5), (1,2), (3,2), (8,2), (10,2), (12,2), (13,1), (16,2), (22,1), (24,2), (26,2), (27,5)]) (.split 12 122 (.close [(0,4), (1,5), (18,1), (20,4)]) (.split 13 0 (.close [(0,4), (2,1), (19,1)]) (.split 7 39 (.close [(0,1), (30,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.split 14 44 (.witness [(7,40), (0,2), (14,44)]) (.close [(0,2), (3,5), (4,2), (10,3), (14,2), (16,2), (18,2), (19,1), (22,2), (25,2), (27,1), (31,2), (32,2)]))) (.close [(0,5), (2,2), (7,2), (8,3), (12,2), (14,2), (16,2), (17,1), (20,2), (23,2), (26,1), (28,2), (30,2)]))))))))) (.split 7 40 (.close [(0,16), (1,13), (14,1), (25,4)]) (.split 14 41 (.close [(0,4), (2,5), (4,8), (15,1), (17,4), (21,4)]) (.split 12 123 (.close [(0,4), (3,5), (16,1), (18,4)]) (.split 13 0 (.close [(0,4), (4,1), (17,1)]) (.split 6 196 (.close [(0,2), (1,4), (4,7), (6,4), (8,2), (9,2), (11,2), (13,4), (14,1), (17,2), (19,2), (20,4), (22,1), (23,1), (27,2)]) (.split 4 10 (.split 6 197 (.close [(0,2), (1,2), (3,1), (4,1), (6,2), (15,2), (22,1), (24,1)]) (.close [(0,4), (3,3), (5,1), (8,1), (11,4), (13,4), (14,4), (16,2), (19,4), (22,3), (23,3), (27,1), (29,4)])) (.close [(0,2), (1,2), (5,3), (7,4), (9,2), (10,2), (12,2), (13,2), (15,1), (18,2), (20,2), (28,2)])))))))) (.close [(0,13), (1,16), (12,1), (23,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (10,78), (11,23), (12,78), (13,78), (15,26), (16,13), (22,14)])

private theorem checkedcase30010 : certcase30010.check [a0, a15, a41, a34, a42, a2, a3, a43, a45, a4, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a43, a45, a4, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a43_valid hhall) (Valid.cons (a45_valid hhall9) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))))))))))))

  exact certcase30010.soundWith xs _ checkedcase30010 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30011 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30011 : certcase30011.check [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30011.sound xs _ checkedcase30011 h

private def certcase30100 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 14 42 (.split 0 0 (.close [(0,4), (5,2), (6,2), (8,2), (9,2), (10,2), (11,1), (12,1), (14,2), (16,2), (24,2), (25,5)]) (.split 0 1 (.split 14 41 (.close [(0,20), (2,5), (7,16), (8,16), (10,16), (11,16), (12,16), (13,8), (16,16), (17,9), (18,16), (19,36), (21,8), (23,20), (26,16)]) (.split 12 121 (.close [(0,4), (3,5), (18,1), (20,4)]) (.close [(0,2), (2,5), (8,2), (9,2), (11,2), (12,2), (13,2), (14,1), (17,2), (19,2), (22,1), (27,2), (28,5)]))) (.split 7 40 (.close [(0,8), (1,5), (3,4), (17,1), (19,4), (23,4)]) (.close [(0,10), (4,5), (7,4), (8,4), (10,4), (11,4), (12,4), (13,2), (16,4), (17,1), (18,4), (19,4), (21,2), (26,4)])))) (.split 0 0 (.close [(0,4), (1,2), (6,2), (8,2), (10,2), (11,1), (13,1), (14,2), (22,2), (24,2), (25,5)]) (.split 12 121 (.close [(0,4), (1,5), (16,1), (18,4)]) (.split 0 1 (.close [(0,5), (1,2), (3,2), (8,2), (10,2), (12,2), (13,1), (16,2), (22,1), (24,2), (26,2), (27,5)]) (.split 12 122 (.close [(0,4), (1,5), (18,1), (20,4)]) (.split 13 0 (.close [(0,4), (2,1), (19,1)]) (.split 7 39 (.close [(0,1), (30,1)]) (.split 7 40 (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.split 14 44 (.witness [(7,40), (0,2), (14,44)]) (.close [(0,2), (3,5), (4,2), (10,3), (14,2), (16,2), (18,2), (19,1), (22,2), (25,2), (27,1), (31,2), (32,2)]))) (.close [(0,5), (2,2), (7,2), (8,3), (12,2), (14,2), (16,2), (17,1), (20,2), (23,2), (26,1), (28,2), (30,2)]))))))))) (.split 7 40 (.close [(0,16), (1,13), (14,1), (25,4)]) (.split 14 41 (.close [(0,4), (2,5), (4,8), (15,1), (17,4), (21,4)]) (.split 12 123 (.close [(0,4), (3,5), (16,1), (18,4)]) (.split 13 0 (.close [(0,4), (4,1), (17,1)]) (.split 6 196 (.close [(0,2), (1,4), (4,7), (6,4), (8,2), (9,2), (11,2), (13,4), (14,1), (17,2), (19,2), (20,4), (22,1), (23,1), (27,2)]) (.split 4 10 (.split 6 197 (.close [(0,2), (1,2), (3,1), (4,1), (6,2), (15,2), (22,1), (24,1)]) (.close [(0,4), (3,3), (5,1), (8,1), (11,4), (13,4), (14,4), (16,2), (19,4), (22,3), (23,3), (27,1), (29,4)])) (.close [(0,2), (1,2), (5,3), (7,4), (9,2), (10,2), (12,2), (13,2), (15,1), (18,2), (20,2), (28,2)])))))))) (.close [(0,13), (1,16), (12,1), (23,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (10,78), (11,23), (12,78), (13,78), (15,26), (16,13), (22,14)])

private theorem checkedcase30100 : certcase30100.check [a0, a15, a41, a34, a42, a2, a3, a43, a45, a4, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a43, a45, a4, a5, a6, a7, a17, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a43_valid hhall) (Valid.cons (a45_valid hhall9) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))))))))))))

  exact certcase30100.soundWith xs _ checkedcase30100 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30101 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30101 : certcase30101.check [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30101.sound xs _ checkedcase30101 h

private def certcase30110 : Tree :=
  .split 7 41 (.split 0 3 (.split 0 2 (.split 14 42 (.split 7 40 (.split 0 1 (.split 14 41 (.split 0 0 (.close [(0,4), (8,2), (9,2), (11,2), (12,2), (13,2), (14,1), (15,1), (16,2), (18,2), (27,2), (28,5)]) (.close [(0,5), (1,4), (3,8), (17,1), (19,4), (24,4)])) (.split 12 121 (.split 0 0 (.close [(0,4), (9,2), (10,2), (12,2), (13,2), (14,2), (15,1), (16,1), (17,2), (19,2), (28,2), (29,5)]) (.close [(0,5), (1,4), (18,1), (20,4)])) (.close [(0,2), (2,5), (8,2), (9,2), (11,2), (12,2), (13,2), (14,1), (16,2), (18,2), (22,1), (27,2), (28,5)]))) (.close [(0,5), (1,8), (2,4), (15,1), (17,4), (22,4)])) (.close [(0,10), (2,5), (5,4), (6,4), (8,4), (9,4), (10,4), (11,2), (13,4), (14,1), (15,4), (16,4), (19,2), (24,4)])) (.split 12 122 (.split 0 1 (.split 12 121 (.split 0 0 (.close [(0,4), (4,2), (9,2), (11,2), (13,2), (14,1), (15,1), (16,2), (26,2), (27,2), (28,5)]) (.close [(0,5), (1,4), (17,1), (19,4)])) (.close [(0,2), (1,5), (3,2), (8,2), (10,2), (12,2), (13,1), (15,2), (22,1), (24,2), (26,2), (27,5)])) (.close [(0,5), (1,4), (15,1), (17,4)])) (.split 13 0 (.close [(0,20), (1,4), (7,2), (9,2), (11,2), (12,1), (14,2), (15,5), (19,2), (20,1), (25,2), (26,1)]) (.split 7 40 (.split 7 39 (.close [(0,1), (28,1)]) (.split 0 1 (.close [(0,5), (1,1), (4,4), (10,2), (12,2), (14,2), (15,1), (17,2), (21,2), (24,1), (28,2)]) (.split 14 43 (.witness [(7,40), (0,2), (14,43)]) (.split 14 44 (.witness [(7,40), (0,2), (14,44)]) (.close [(0,2), (3,5), (5,2), (8,3), (12,2), (14,2), (16,2), (17,1), (19,2), (22,2), (26,1), (28,2), (30,2)]))))) (.close [(0,5), (1,2), (3,2), (4,3), (8,2), (10,2), (12,2), (13,1), (15,2), (18,2), (21,1), (25,2), (26,2)]))))) (.split 7 40 (.close [(0,16), (1,13), (13,1), (25,4)]) (.split 14 41 (.close [(0,4), (2,5), (4,8), (14,1), (16,4), (21,4)]) (.split 12 123 (.close [(0,4), (3,5), (15,1), (17,4)]) (.split 13 0 (.close [(0,4), (4,1), (16,1)]) (.split 6 196 (.close [(0,2), (1,4), (4,7), (6,4), (8,2), (9,2), (11,2), (13,4), (14,1), (16,2), (18,2), (19,4), (22,1), (23,1), (27,2)]) (.split 4 10 (.split 6 197 (.close [(0,2), (1,2), (3,1), (4,1), (6,2), (15,2), (21,1), (24,1)]) (.close [(0,4), (3,3), (5,1), (8,1), (11,4), (13,4), (14,4), (16,2), (18,4), (21,3), (22,3), (27,1), (29,4)])) (.close [(0,2), (1,2), (5,3), (7,4), (9,2), (10,2), (12,2), (13,2), (15,1), (17,2), (19,2), (28,2)])))))))) (.close [(0,13), (1,16), (11,1), (23,4)])) (.close [(0,139), (1,78), (3,26), (4,78), (5,52), (6,78), (7,39), (9,78), (10,23), (11,78), (12,78), (15,26), (16,13), (22,14)])

private theorem checkedcase30110 : certcase30110.check [a0, a15, a41, a34, a42, a2, a3, a43, a4, a5, a6, a7, a17, a26, a31, a8, a18, a19, a20, a44, a10, a11] profiles = true := rfl

theorem case30110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a0, a15, a41, a34, a42, a2, a3, a43, a4, a5, a6, a7, a17, a26, a31, a8, a18, a19, a20, a44, a10, a11] :=
    (Valid.cons (a0_valid hc1) (Valid.cons (a15_valid hc4) (Valid.cons (a41_valid hcut3) (Valid.cons (a34_valid he) (Valid.cons (a42_valid hr9) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a43_valid hhall) (Valid.cons (a4_valid hcap) (Valid.cons (a5_valid hgl) (Valid.cons (a6_valid zd) (Valid.cons (a7_valid hI) (Valid.cons (a17_valid hf4) (Valid.cons (a26_valid hf9) (Valid.cons (a31_valid hl4) (Valid.cons (a8_valid hl9) (Valid.cons (a18_valid hphys) (Valid.cons (a19_valid hv4) (Valid.cons (a20_valid hv9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a11_valid outside) (valid_nil xs)))))))))))))))))))))))

  exact certcase30110.soundWith xs _ checkedcase30110 h (excludeProfiles c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices excluded)

private def certcase30111 : Tree :=
  .close [(0,2), (1,2), (2,2), (3,1), (4,2), (5,2), (6,1), (7,2), (8,1), (9,1)]

private theorem checkedcase30111 : certcase30111.check [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] [] = true := rfl

theorem case30111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by

  let xs := familyValues c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices

  have h : Valid xs [a15, a34, a2, a3, a4, a17, a8, a44, a10, a13] :=
    (Valid.cons (a15_valid hc4) (Valid.cons (a34_valid he) (Valid.cons (a2_valid hreserve0) (Valid.cons (a3_valid hreserve1) (Valid.cons (a4_valid hcap) (Valid.cons (a17_valid hf4) (Valid.cons (a8_valid hl9) (Valid.cons (a44_valid hqa) (Valid.cons (a10_valid hp0) (Valid.cons (a13_valid surplus) (valid_nil xs)))))))))))

  exact certcase30111.sound xs _ checkedcase30111 h

end Matmul4x4.Proofs.Cap448FamilyCounts
