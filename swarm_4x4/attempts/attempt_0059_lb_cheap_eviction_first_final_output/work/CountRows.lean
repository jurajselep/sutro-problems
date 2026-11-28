import Matmul4x4.Proofs.ResidentCut

set_option maxHeartbeats 32000000 in
theorem cap_rows (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 756 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 588 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hcap : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 375) :
    (n₄, m₄, q₄, e₄) = (28,11,1,12) ∨
    (n₄, m₄, q₄, e₄) = (28,8,2,12) ∨
    (n₄, m₄, q₄, e₄) = (28,9,2,12) ∨
    (n₄, m₄, q₄, e₄) = (29,8,1,12) ∨
    (n₄, m₄, q₄, e₄) = (29,9,0,13) ∨
    (n₄, m₄, q₄, e₄) = (29,9,1,12) := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
