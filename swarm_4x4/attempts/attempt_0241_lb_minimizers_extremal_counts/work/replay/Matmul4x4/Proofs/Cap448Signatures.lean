import Matmul4x4.Proofs.TwoFinalCuts

namespace Matmul4x4.Proofs.Cap448Signatures

set_option maxHeartbeats 2000000

/-- Complete read signatures conditional on the exact endpoint family (36, 0, 51). -/
theorem family36 (n0 n1 n4 m4 q4 t0 q1 e4 r9 r16 r25 d : Nat)
    (touch1 : 31 ≤ n1) (touch4 : 28 ≤ n4)
    (cut : 93 ≤ 3*n4+m4+3*q4) (exit4 : 12 ≤ e4) (spill4 : 13 ≤ e4+q4)
    (cut9 : 34 ≤ r9) (cut16 : 20 ≤ r16) (cut25 : 10 ≤ r25)
    (reserve0 : n0+140+d ≤ t0) (reserve1 : 68+2*d ≤ 2*q1)
    (cost : n1+n4+m4+q4+t0+q1+e4+r9+r16+r25+67 ≤ 448)
    (hall4 : 124 ≤ 2*n0+2*m4+2*d)
    (hall9 : 176 ≤ 2*n0+2*r9+2*d)
    (copy4 : 260 ≤ n0+2*m4+t0) (copy9 : 312 ≤ n0+2*r9+t0)
    (cover4 : 51 ≤ n1+m4+d+4) (cover9 : 73 ≤ n1+r9+d)
    (both4 : 102 ≤ n0+m4+2*d+36) (both9 : 102 ≤ n0+r9+2*d+10)
    (endpointHall9 : 177 ≤ 2*(n0+r9+d))
    (bands : 91+n4 ≤ n1+r9+n0+d)
    (overlap : q4 ≤ 2 → 96 ≤ 3*n4+m4+q4+2*(q4-1))
    (finals : q4 ≤ 2 → TwoFinalCuts.loss q4 ≤ n4+m4)
    (create4 : 200 ≤ m4+t0)
    (create9 : 226 ≤ t0+r9)
    (create4alt : 201 ≤ m4+t0 ∨ 64 ≤ n0+m4)
    (create9alt : 227 ≤ t0+r9 ∨ 90 ≤ n0+r9) :
  False := by
  rcases create4alt with alt4 | alt4 <;> rcases create9alt with alt9 | alt9
  all_goals
    by_cases case0 : q4=0
    · have a := overlap (by omega)
      have b := finals (by omega)
      simp [TwoFinalCuts.loss,case0] at a b
      omega
    · by_cases case1 : q4=1
      · have a := overlap (by omega)
        have b := finals (by omega)
        simp [TwoFinalCuts.loss,case1] at a b
        omega
      · by_cases case2 : q4=2
        · have a := overlap (by omega)
          have b := finals (by omega)
          simp [TwoFinalCuts.loss,case2] at a b
          omega
        · have : 3 ≤ q4 := by omega
          omega

/-- Complete read signatures conditional on the exact endpoint family (37, 0, 48). -/
theorem family37 (n0 n1 n4 m4 q4 t0 q1 e4 r9 r16 r25 d : Nat)
    (touch1 : 31 ≤ n1) (touch4 : 28 ≤ n4)
    (cut : 93 ≤ 3*n4+m4+3*q4) (exit4 : 12 ≤ e4) (spill4 : 13 ≤ e4+q4)
    (cut9 : 34 ≤ r9) (cut16 : 20 ≤ r16) (cut25 : 10 ≤ r25)
    (reserve0 : n0+143+d ≤ t0) (reserve1 : 69+2*d ≤ 2*q1)
    (cost : n1+n4+m4+q4+t0+q1+e4+r9+r16+r25+68 ≤ 448)
    (hall4 : 120 ≤ 2*n0+2*m4+2*d)
    (hall9 : 172 ≤ 2*n0+2*r9+2*d)
    (copy4 : 258 ≤ n0+2*m4+t0) (copy9 : 310 ≤ n0+2*r9+t0)
    (cover4 : 48 ≤ n1+m4+d+4) (cover9 : 70 ≤ n1+r9+d)
    (both4 : 96 ≤ n0+m4+2*d+36) (both9 : 96 ≤ n0+r9+2*d+10)
    (endpointHall9 : 172 ≤ 2*(n0+r9+d))
    (bands : 89+n4 ≤ n1+r9+n0+d)
    (overlap : q4 ≤ 2 → 96 ≤ 3*n4+m4+q4+2*(q4-1))
    (finals : q4 ≤ 2 → TwoFinalCuts.loss q4 ≤ n4+m4)
    (create4 : 198 ≤ m4+t0)
    (create9 : 224 ≤ t0+r9)
    (create4alt : 199 ≤ m4+t0 ∨ 60 ≤ n0+m4)
    (create9alt : 225 ≤ t0+r9 ∨ 86 ≤ n0+r9) :
  n0 = 47 ∧ n1 = 31 ∧ n4 = 28 ∧ m4 = 13 ∧ q4 = 2 ∧ t0 = 190 ∧ q1 = 35 ∧ e4 = 12 ∧ r9 = 39 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 0
  ∨ n0 = 46 ∧ n1 = 31 ∧ n4 = 28 ∧ m4 = 14 ∧ q4 = 1 ∧ t0 = 189 ∧ q1 = 35 ∧ e4 = 12 ∧ r9 = 40 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 0
  ∨ n0 = 48 ∧ n1 = 32 ∧ n4 = 28 ∧ m4 = 12 ∧ q4 = 2 ∧ t0 = 191 ∧ q1 = 35 ∧ e4 = 12 ∧ r9 = 38 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 0
  ∨ n0 = 49 ∧ n1 = 33 ∧ n4 = 28 ∧ m4 = 11 ∧ q4 = 2 ∧ t0 = 192 ∧ q1 = 35 ∧ e4 = 12 ∧ r9 = 37 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 0
  ∨ n0 = 47 ∧ n1 = 31 ∧ n4 = 28 ∧ m4 = 12 ∧ q4 = 2 ∧ t0 = 191 ∧ q1 = 36 ∧ e4 = 12 ∧ r9 = 38 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 1
  ∨ n0 = 48 ∧ n1 = 32 ∧ n4 = 28 ∧ m4 = 11 ∧ q4 = 2 ∧ t0 = 192 ∧ q1 = 36 ∧ e4 = 12 ∧ r9 = 37 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 1
  ∨ n0 = 47 ∧ n1 = 31 ∧ n4 = 28 ∧ m4 = 11 ∧ q4 = 2 ∧ t0 = 192 ∧ q1 = 37 ∧ e4 = 12 ∧ r9 = 37 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 2
  ∨ n0 = 47 ∧ n1 = 31 ∧ n4 = 28 ∧ m4 = 14 ∧ q4 = 1 ∧ t0 = 190 ∧ q1 = 35 ∧ e4 = 12 ∧ r9 = 39 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 0 := by
  rcases create4alt with alt4 | alt4 <;> rcases create9alt with alt9 | alt9
  all_goals
    by_cases case0 : q4=0
    · have a := overlap (by omega)
      have b := finals (by omega)
      simp [TwoFinalCuts.loss,case0] at a b
      omega
    · by_cases case1 : q4=1
      · have a := overlap (by omega)
        have b := finals (by omega)
        simp [TwoFinalCuts.loss,case1] at a b
        omega
      · by_cases case2 : q4=2
        · have a := overlap (by omega)
          have b := finals (by omega)
          simp [TwoFinalCuts.loss,case2] at a b
          omega
        · have : 3 ≤ q4 := by omega
          omega

/-- Complete read signatures conditional on the exact endpoint family (38, 0, 46). -/
theorem family38 (n0 n1 n4 m4 q4 t0 q1 e4 r9 r16 r25 d : Nat)
    (touch1 : 31 ≤ n1) (touch4 : 28 ≤ n4)
    (cut : 93 ≤ 3*n4+m4+3*q4) (exit4 : 12 ≤ e4) (spill4 : 13 ≤ e4+q4)
    (cut9 : 34 ≤ r9) (cut16 : 20 ≤ r16) (cut25 : 10 ≤ r25)
    (reserve0 : n0+146+d ≤ t0) (reserve1 : 70+2*d ≤ 2*q1)
    (cost : n1+n4+m4+q4+t0+q1+e4+r9+r16+r25+69 ≤ 448)
    (hall4 : 116 ≤ 2*n0+2*m4+2*d)
    (hall9 : 168 ≤ 2*n0+2*r9+2*d)
    (copy4 : 256 ≤ n0+2*m4+t0) (copy9 : 308 ≤ n0+2*r9+t0)
    (cover4 : 46 ≤ n1+m4+d+4) (cover9 : 68 ≤ n1+r9+d)
    (both4 : 92 ≤ n0+m4+2*d+36) (both9 : 92 ≤ n0+r9+2*d+10)
    (endpointHall9 : 168 ≤ 2*(n0+r9+d))
    (bands : 87+n4 ≤ n1+r9+n0+d)
    (overlap : q4 ≤ 2 → 96 ≤ 3*n4+m4+q4+2*(q4-1))
    (finals : q4 ≤ 2 → TwoFinalCuts.loss q4 ≤ n4+m4)
    (create4 : 196 ≤ m4+t0)
    (create9 : 222 ≤ t0+r9)
    (create4alt : 197 ≤ m4+t0 ∨ 56 ≤ n0+m4)
    (create9alt : 223 ≤ t0+r9 ∨ 82 ≤ n0+r9) :
  n0 = 47 ∧ n1 = 31 ∧ n4 = 28 ∧ m4 = 11 ∧ q4 = 2 ∧ t0 = 193 ∧ q1 = 35 ∧ e4 = 12 ∧ r9 = 37 ∧ r16 = 20 ∧ r25 = 10 ∧ d = 0 := by
  rcases create4alt with alt4 | alt4 <;> rcases create9alt with alt9 | alt9
  all_goals
    by_cases case0 : q4=0
    · have a := overlap (by omega)
      have b := finals (by omega)
      simp [TwoFinalCuts.loss,case0] at a b
      omega
    · by_cases case1 : q4=1
      · have a := overlap (by omega)
        have b := finals (by omega)
        simp [TwoFinalCuts.loss,case1] at a b
        omega
      · by_cases case2 : q4=2
        · have a := overlap (by omega)
          have b := finals (by omega)
          simp [TwoFinalCuts.loss,case2] at a b
          omega
        · have : 3 ≤ q4 := by omega
          omega

end Matmul4x4.Proofs.Cap448Signatures
