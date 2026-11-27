import Matmul4x4.Proofs.Pigeonhole

theorem smallTiers_succ (c n₀ n₁ n₄ m₄ q₄ e₄ t₀ prod : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (hcut : 95 ≤ 3*n₄ + m₄ + 4*q₄)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀)
    (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hround : 268 + 2 * ((5*c + 3) / 4) ≤ t₀ + m₄ + 2*prod)
    (hfour : 112 ≤ 4*n₄ + m₄)
    (hcw : 44 ≤ n₄ + m₄ + q₄ + e₄) (he : 12 ≤ e₄)
    (hfloor : 41 ≤ prod) :
    335 ≤ t₀ + (n₁ + prod + 32) + (n₄ + m₄ + q₄ + e₄) := by
  by_cases h : 335 ≤ t₀ + (n₁ + prod + 32) + (n₄ + m₄ + q₄ + e₄)
  · exact h
  have hc : 1 ≤ c := by omega
  have hc' : c ≤ 5 := by omega
  have hp : prod ≤ 42 := by omega
  have hc'' : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases hc'' with rfl | rfl | rfl | rfl | rfl <;> omega
