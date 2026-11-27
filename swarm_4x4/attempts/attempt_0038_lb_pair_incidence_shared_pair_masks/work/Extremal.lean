import Matmul4x4.Proofs.CheapForms

namespace Matmul4x4.Proofs.PairIncidence

theorem saturated_cases (c n₀ n₁ n₄ m₄ q₄ t₀ prod d : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (hcut : 95 ≤ 3*n₄ + m₄ + 4*q₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀)
    (hcover : 2*d + 2*prod + 28 ≤ t₀ + m₄)
    (hinc : 480 + 5*c ≤ 4*d + 8*prod)
    (hcost : t₀ + (n₁ + prod + 32) + (n₄ + m₄ + q₄) ≤ 321) :
    c = 0 ∧ ((prod = 38 ∧ d = 44) ∨ (prod = 39 ∧ d = 42) ∨ (prod = 40 ∧ d = 40)) := by
  have hc6 : c ≤ 6 := by omega
  have hlow : 35 ≤ prod := by omega
  have hhigh : prod ≤ 44 := by omega
  have hs : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
  rcases hs with h | h | h | h | h | h | h <;> subst c <;> omega

theorem saturation_cut (prod d r bad inactive : Nat) (hd : 32 ≤ d)
    (hweighted : 4*d ≤ 2*prod + 3*r + 2*bad)
    (havg : bad ≤ 5*inactive)
    (hproject : r + 4*inactive ≤ 8 + 2*(d-32)) : 84 ≤ prod + d := by
  omega

theorem extension_rank_contradiction (prod d r bad inactive : Nat)
    (he : (prod = 38 ∧ d = 44) ∨ (prod = 39 ∧ d = 42) ∨ (prod = 40 ∧ d = 40))
    (hweighted : 4*d ≤ 2*prod + 3*r + 2*bad)
    (havg : bad ≤ 5*inactive)
    (hproject : r + 4*inactive ≤ 8 + 2*(d-32)) : False := by
  omega

end Matmul4x4.Proofs.PairIncidence

#print axioms Matmul4x4.Proofs.PairIncidence.saturated_cases

#print axioms Matmul4x4.Proofs.PairIncidence.saturation_cut
