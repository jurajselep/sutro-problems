import Matmul4x4.Proofs.PairSaturation

set_option maxHeartbeats 10000000 in
theorem scalar (cost c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ d : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (hcut : 95 ≤ 3*n₄ + m₄ + 4*q₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀)
    (hdlo : 480 + 5*c ≤ 4*d + 8*prod) (hdhi : 2*d + 2*prod + 28 ≤ t₀+m₄)
    (hq₁ : prod + 32 ≤ 2 * q₁) (hq1min : 32 ≤ q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+2*q₄)
    (hcost : t₀ + n₁ + prod + q₁ + n₄ + m₄ + q₄ + e₄ + 92 ≤ cost)
    (hle : cost ≤ 430) :
    (prod = 38 ∧ d = 44) ∨ (prod = 39 ∧ d = 42) := by
  have hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod := by omega
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  have hcases : prod ≤ 37 ∨ prod = 38 ∨ prod = 39 ∨ 40 ≤ prod := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    rcases hcharge with h | h <;> rcases hcases with ha | ha | ha | ha <;> omega
  · rcases hcharge with h | h <;> rcases hcases with ha | ha | ha | ha <;> omega
