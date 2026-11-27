import Matmul4x4.Proofs.FourUse

example (c n₀ n₁ n₄ m₀ m₄ q₀ q₁ q₄ t₀ prod : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (hcut : 95 ≤ 3*n₄ + m₄ + 4*q₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hsplit : t₀ = n₀ + m₀ + q₀) (hm : 2*prod ≤ m₀) (hq : 32 ≤ q₁)
    (hw : 2*prod+64 ≤ q₀+2*q₁) :
    322 ≤ t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄) := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  omega
