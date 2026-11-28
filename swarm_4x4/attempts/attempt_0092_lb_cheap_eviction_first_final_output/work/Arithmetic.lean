import Matmul4x4.Proofs.TwoFinalCuts
namespace Matmul4x4.Proofs
set_option maxHeartbeats 8000000 in
private theorem small_tiers (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (htwo : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 760 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 590 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      524 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 568 + c ≤ 4*(r₉+n₁+d)+8*prod) :

    381 ≤ t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    have hnew := htwo hq
    have hcases : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      simp only [TwoFinalCuts.loss, Nat.reduceEq, if_true, if_false] at hnew <;>
      rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind

