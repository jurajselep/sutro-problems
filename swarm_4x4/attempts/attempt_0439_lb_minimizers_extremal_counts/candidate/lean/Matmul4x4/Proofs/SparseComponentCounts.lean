import Matmul4x4.Proofs.CancellationComponentArithmetic
import Matmul4x4.Proofs.TwoFinalCuts

namespace Matmul4x4.Proofs.SparseComponentCounts

set_option maxHeartbeats 16000000 in
/-- At cap 448 the accepted read-count and endpoint bounds are incompatible
with the cancellation-aware component budget. -/
theorem impossible (c n₀ n₁ n₄ m q t p q₁ e r d H g D : Nat)
    (hc1 : 31 ≤ c+n₁) (hc4 : 28 ≤ c+n₄)
    (he : 12 ≤ e) (hspill : 13 ≤ q+e)
    (reserve0 : n₀+3*p+d+32 ≤ t)
    (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cap : n₁+n₄+m+q+t+p+q₁+e+r ≤ 387)
    (hg : c ≤ 4*g) (hi : c+g+120 ≤ H)
    (hall9 : 2*H+76 ≤ 3*c+2*n₀+4*p+2*r+2*d)
    (physical : H ≤ 2*p+D)
    (vertices9 : D+22 ≤ c+n₁+r+d)
    (finals : q ≤ 2 → TwoFinalCuts.loss q ≤ n₄+m)
    (creation : (2*H+29 ≤ m+t+2*p) ∨ (2*H ≤ n₀+m+4*p+36))
    (surplus : (3*c+g+152 ≤ 4*p ∧ 39 ≤ p) ∨ (5*c+485 ≤ 4*H))
    (component : 1920+22*D ≤ 30*(4+m+n₀+d)+26*p) : False := by
  have hdepth : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
  rcases hdepth with eq | eq | eq | hq0
  · have hq0 : q ≤ 0 := eq.le
    have hmass := finals (by omega)
    rw [eq] at hmass
    change 43 ≤ n₄+m at hmass
    rcases creation with hcreation | hcreation <;>
      rcases surplus with ⟨hthreshold,hprod⟩ | hsurplus
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hc1) (Nat.mul_le_mul_left 26 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 reserve0) (Nat.mul_le_mul_left 13 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 cap) (Nat.mul_le_mul_left 9 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 26 hi) (Nat.mul_le_mul_left 13 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hmass) (Nat.mul_le_mul_left 10 hthreshold)) (Nat.add_le_add (Nat.mul_le_mul_left 25 hprod) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))))
      omega -splitDisjunctions
    · by_cases hlo0 : D ≤ 51
      · exact (by
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 hc4) (Nat.mul_le_mul_left 240 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 240 reserve0) (Nat.mul_le_mul_left 120 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 cap) (Nat.mul_le_mul_left 436 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 240 vertices9) (Nat.mul_le_mul_left 8 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109 hsurplus) (Nat.mul_le_mul_left 20 hlo0)) (Nat.mul_le_mul_left 65 (Nat.zero_le c))))
          omega -splitDisjunctions
        )
      · have hhi0 : 52 ≤ D := by omega
        by_cases hlo1 : p ≤ 34
        · exact (by
            by_cases hlo2 : D ≤ 53
            · exact (by
                have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 physical) (Nat.mul_le_mul_left 1 hsurplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hlo1) (Nat.mul_le_mul_left 4 hlo2))) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))
                omega -splitDisjunctions
              )
            · have hhi2 : 54 ≤ D := by omega
              have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 248 hc4) (Nat.mul_le_mul_left 248 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 reserve0) (Nat.mul_le_mul_left 124 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 248 cap) (Nat.mul_le_mul_left 248 vertices9)) (Nat.add_le_add (Nat.mul_le_mul_left 1 component) (Nat.mul_le_mul_left 218 hcreation)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109 hsurplus) (Nat.mul_le_mul_left 270 hhi2)) (Nat.mul_le_mul_left 49 (Nat.zero_le c))))
              omega -splitDisjunctions
          )
        · have hhi1 : 35 ≤ p := by omega
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hc4) (Nat.mul_le_mul_left 30 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 reserve0) (Nat.mul_le_mul_left 15 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap) (Nat.mul_le_mul_left 48 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 30 vertices9) (Nat.mul_le_mul_left 1 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 hsurplus) (Nat.mul_le_mul_left 4 hhi0)) (Nat.mul_le_mul_left 13 hhi1)))
          omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hc1) (Nat.mul_le_mul_left 26 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 reserve0) (Nat.mul_le_mul_left 13 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 cap) (Nat.mul_le_mul_left 9 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 26 hi) (Nat.mul_le_mul_left 13 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hmass) (Nat.mul_le_mul_left 10 hthreshold)) (Nat.add_le_add (Nat.mul_le_mul_left 25 hprod) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))))
      omega -splitDisjunctions
    · by_cases hlo0 : D ≤ 51
      · exact (by
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 hc4) (Nat.mul_le_mul_left 240 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 240 reserve0) (Nat.mul_le_mul_left 120 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 cap) (Nat.mul_le_mul_left 436 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 240 vertices9) (Nat.mul_le_mul_left 8 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109 hsurplus) (Nat.mul_le_mul_left 20 hlo0)) (Nat.mul_le_mul_left 65 (Nat.zero_le c))))
          omega -splitDisjunctions
        )
      · have hhi0 : 52 ≤ D := by omega
        by_cases hlo1 : p ≤ 34
        · exact (by
            have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hc4) (Nat.mul_le_mul_left 4 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 reserve0) (Nat.mul_le_mul_left 2 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cap) (Nat.mul_le_mul_left 4 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 4 vertices9) (Nat.mul_le_mul_left 4 hcreation)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 hsurplus) (Nat.mul_le_mul_left 6 hlo1)) (Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.zero_le c)) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))))
            omega -splitDisjunctions
          )
        · have hhi1 : 35 ≤ p := by omega
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 hc4) (Nat.mul_le_mul_left 150 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 150 reserve0) (Nat.mul_le_mul_left 75 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 cap) (Nat.mul_le_mul_left 150 vertices9)) (Nat.add_le_add (Nat.mul_le_mul_left 1 component) (Nat.mul_le_mul_left 120 hcreation)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hsurplus) (Nat.mul_le_mul_left 172 hhi0)) (Nat.add_le_add (Nat.mul_le_mul_left 169 hhi1) (Nat.mul_le_mul_left 120 (Nat.zero_le d)))))
          omega -splitDisjunctions
  · have hq0 : q ≤ 1 := eq.le
    have hq1 : 1 ≤ q := eq.ge
    have hmass := finals (by omega)
    rw [eq] at hmass
    change 42 ≤ n₄+m at hmass
    rcases creation with hcreation | hcreation <;>
      rcases surplus with ⟨hthreshold,hprod⟩ | hsurplus
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hc1) (Nat.mul_le_mul_left 26 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 reserve0) (Nat.mul_le_mul_left 13 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 cap) (Nat.mul_le_mul_left 9 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 26 hi) (Nat.mul_le_mul_left 13 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hmass) (Nat.mul_le_mul_left 10 hthreshold)) (Nat.add_le_add (Nat.mul_le_mul_left 25 hprod) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))))
      omega -splitDisjunctions
    · by_cases hlo0 : D ≤ 51
      · exact (by
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 hc4) (Nat.mul_le_mul_left 240 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 240 reserve0) (Nat.mul_le_mul_left 120 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 cap) (Nat.mul_le_mul_left 436 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 240 vertices9) (Nat.mul_le_mul_left 8 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109 hsurplus) (Nat.mul_le_mul_left 20 hlo0)) (Nat.mul_le_mul_left 65 (Nat.zero_le c))))
          omega -splitDisjunctions
        )
      · have hhi0 : 52 ≤ D := by omega
        by_cases hlo1 : p ≤ 34
        · exact (by
            by_cases hlo2 : D ≤ 53
            · exact (by
                have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 physical) (Nat.mul_le_mul_left 1 hsurplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hlo1) (Nat.mul_le_mul_left 4 hlo2))) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))
                omega -splitDisjunctions
              )
            · have hhi2 : 54 ≤ D := by omega
              have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 248 hc4) (Nat.mul_le_mul_left 248 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 reserve0) (Nat.mul_le_mul_left 124 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 248 cap) (Nat.mul_le_mul_left 248 vertices9)) (Nat.add_le_add (Nat.mul_le_mul_left 1 component) (Nat.mul_le_mul_left 218 hcreation)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109 hsurplus) (Nat.mul_le_mul_left 270 hhi2)) (Nat.mul_le_mul_left 49 (Nat.zero_le c))))
              omega -splitDisjunctions
          )
        · have hhi1 : 35 ≤ p := by omega
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hc4) (Nat.mul_le_mul_left 30 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 reserve0) (Nat.mul_le_mul_left 15 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap) (Nat.mul_le_mul_left 48 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 30 vertices9) (Nat.mul_le_mul_left 1 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 hsurplus) (Nat.mul_le_mul_left 4 hhi0)) (Nat.mul_le_mul_left 13 hhi1)))
          omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hc1) (Nat.mul_le_mul_left 26 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 reserve0) (Nat.mul_le_mul_left 13 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 cap) (Nat.mul_le_mul_left 9 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 26 hi) (Nat.mul_le_mul_left 13 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 hmass) (Nat.mul_le_mul_left 10 hthreshold)) (Nat.add_le_add (Nat.mul_le_mul_left 25 hprod) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))))
      omega -splitDisjunctions
    · by_cases hlo0 : D ≤ 51
      · exact (by
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 hc4) (Nat.mul_le_mul_left 240 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 240 reserve0) (Nat.mul_le_mul_left 120 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 cap) (Nat.mul_le_mul_left 436 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 240 vertices9) (Nat.mul_le_mul_left 8 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109 hsurplus) (Nat.mul_le_mul_left 20 hlo0)) (Nat.mul_le_mul_left 65 (Nat.zero_le c))))
          omega -splitDisjunctions
        )
      · have hhi0 : 52 ≤ D := by omega
        by_cases hlo1 : p ≤ 34
        · exact (by
            have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hc4) (Nat.mul_le_mul_left 4 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 reserve0) (Nat.mul_le_mul_left 2 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cap) (Nat.mul_le_mul_left 4 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 4 vertices9) (Nat.mul_le_mul_left 4 hcreation)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 hsurplus) (Nat.mul_le_mul_left 6 hlo1)) (Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.zero_le c)) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))))
            omega -splitDisjunctions
          )
        · have hhi1 : 35 ≤ p := by omega
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 hc4) (Nat.mul_le_mul_left 150 hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 150 reserve0) (Nat.mul_le_mul_left 75 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 cap) (Nat.mul_le_mul_left 150 vertices9)) (Nat.add_le_add (Nat.mul_le_mul_left 1 component) (Nat.mul_le_mul_left 120 hcreation)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hsurplus) (Nat.mul_le_mul_left 172 hhi0)) (Nat.add_le_add (Nat.mul_le_mul_left 169 hhi1) (Nat.mul_le_mul_left 120 (Nat.zero_le d)))))
          omega -splitDisjunctions
  · have hq0 : q ≤ 2 := eq.le
    have hq1 : 2 ≤ q := eq.ge
    have hmass := finals (by omega)
    rw [eq] at hmass
    change 39 ≤ n₄+m at hmass
    rcases creation with hcreation | hcreation <;>
      rcases surplus with ⟨hthreshold,hprod⟩ | hsurplus
    · by_cases hlo0 : c ≤ 0
      · exact (by
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hc1) (Nat.mul_le_mul_left 4 he)) (Nat.add_le_add (Nat.mul_le_mul_left 4 reserve0) (Nat.mul_le_mul_left 2 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cap) (Nat.mul_le_mul_left 1 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 4 hi) (Nat.mul_le_mul_left 2 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hmass) (Nat.mul_le_mul_left 4 hq1)) (Nat.add_le_add (Nat.mul_le_mul_left 10 hprod) (Nat.mul_le_mul_left 5 hlo0))) (Nat.mul_le_mul_left 4 (Nat.zero_le d))))
          omega -splitDisjunctions
        )
      · have hhi0 : 1 ≤ c := by omega
        by_cases hlo1 : g ≤ 0
        · exact (by
            have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 hg) (Nat.mul_le_mul_left 1 hhi0)) (Nat.mul_le_mul_left 4 hlo1))
            omega -splitDisjunctions
          )
        · have hhi1 : 1 ≤ g := by omega
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 hc1) (Nat.mul_le_mul_left 90 hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 124 he) (Nat.mul_le_mul_left 124 reserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 62 reserve1) (Nat.mul_le_mul_left 124 cap)) (Nat.add_le_add (Nat.mul_le_mul_left 190 hi) (Nat.mul_le_mul_left 17 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 physical) (Nat.mul_le_mul_left 90 vertices9)) (Nat.add_le_add (Nat.mul_le_mul_left 3 component) (Nat.mul_le_mul_left 34 hmass))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 124 hq1) (Nat.mul_le_mul_left 25 hthreshold)) (Nat.add_le_add (Nat.mul_le_mul_left 215 hhi1) (Nat.mul_le_mul_left 34 (Nat.zero_le d))))))
          omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 hc4) (Nat.mul_le_mul_left 64 he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 reserve0) (Nat.mul_le_mul_left 32 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 cap) (Nat.mul_le_mul_left 108 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 64 vertices9) (Nat.mul_le_mul_left 2 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 hq1) (Nat.mul_le_mul_left 4 hcreation)) (Nat.add_le_add (Nat.mul_le_mul_left 29 hsurplus) (Nat.mul_le_mul_left 17 (Nat.zero_le c)))))
      omega -splitDisjunctions
    · by_cases hlo0 : c ≤ 0
      · exact (by
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hc1) (Nat.mul_le_mul_left 4 he)) (Nat.add_le_add (Nat.mul_le_mul_left 4 reserve0) (Nat.mul_le_mul_left 2 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cap) (Nat.mul_le_mul_left 1 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 4 hi) (Nat.mul_le_mul_left 2 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hmass) (Nat.mul_le_mul_left 4 hq1)) (Nat.add_le_add (Nat.mul_le_mul_left 10 hprod) (Nat.mul_le_mul_left 5 hlo0))) (Nat.mul_le_mul_left 4 (Nat.zero_le d))))
          omega -splitDisjunctions
        )
      · have hhi0 : 1 ≤ c := by omega
        by_cases hlo1 : g ≤ 0
        · exact (by
            have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 hg) (Nat.mul_le_mul_left 1 hhi0)) (Nat.mul_le_mul_left 4 hlo1))
            omega -splitDisjunctions
          )
        · have hhi1 : 1 ≤ g := by omega
          have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 hc1) (Nat.mul_le_mul_left 90 hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 124 he) (Nat.mul_le_mul_left 124 reserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 62 reserve1) (Nat.mul_le_mul_left 124 cap)) (Nat.add_le_add (Nat.mul_le_mul_left 190 hi) (Nat.mul_le_mul_left 17 hall9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 physical) (Nat.mul_le_mul_left 90 vertices9)) (Nat.add_le_add (Nat.mul_le_mul_left 3 component) (Nat.mul_le_mul_left 34 hmass))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 124 hq1) (Nat.mul_le_mul_left 25 hthreshold)) (Nat.add_le_add (Nat.mul_le_mul_left 215 hhi1) (Nat.mul_le_mul_left 34 (Nat.zero_le d))))))
          omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hc4) (Nat.mul_le_mul_left 200 he)) (Nat.add_le_add (Nat.mul_le_mul_left 200 reserve0) (Nat.mul_le_mul_left 100 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 cap) (Nat.mul_le_mul_left 332 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 200 vertices9) (Nat.mul_le_mul_left 6 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hq1) (Nat.mul_le_mul_left 20 hcreation)) (Nat.add_le_add (Nat.mul_le_mul_left 93 hsurplus) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.mul_le_mul_left 20 (Nat.zero_le d))))
      omega -splitDisjunctions
  · skip
    rcases creation with hcreation | hcreation <;>
      rcases surplus with ⟨hthreshold,hprod⟩ | hsurplus
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hc4) (Nat.mul_le_mul_left 30 he)) (Nat.add_le_add (Nat.mul_le_mul_left 30 reserve0) (Nat.mul_le_mul_left 15 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap) (Nat.mul_le_mul_left 13 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 52 hi) (Nat.mul_le_mul_left 52 physical)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 vertices9) (Nat.mul_le_mul_left 1 component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hq0) (Nat.mul_le_mul_left 5 hprod))) (Nat.mul_le_mul_left 5 (Nat.zero_le c))))
      omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 hc4) (Nat.mul_le_mul_left 64 he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 reserve0) (Nat.mul_le_mul_left 32 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 cap) (Nat.mul_le_mul_left 108 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 64 vertices9) (Nat.mul_le_mul_left 2 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 hq0) (Nat.mul_le_mul_left 4 hcreation)) (Nat.add_le_add (Nat.mul_le_mul_left 29 hsurplus) (Nat.mul_le_mul_left 17 (Nat.zero_le c)))))
      omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hc4) (Nat.mul_le_mul_left 30 he)) (Nat.add_le_add (Nat.mul_le_mul_left 30 reserve0) (Nat.mul_le_mul_left 15 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap) (Nat.mul_le_mul_left 13 hg)) (Nat.add_le_add (Nat.mul_le_mul_left 52 hi) (Nat.mul_le_mul_left 52 physical)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 vertices9) (Nat.mul_le_mul_left 1 component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hq0) (Nat.mul_le_mul_left 5 hprod))) (Nat.mul_le_mul_left 5 (Nat.zero_le c))))
      omega -splitDisjunctions
    · have contradiction := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hc4) (Nat.mul_le_mul_left 200 he)) (Nat.add_le_add (Nat.mul_le_mul_left 200 reserve0) (Nat.mul_le_mul_left 100 reserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 cap) (Nat.mul_le_mul_left 332 physical)) (Nat.add_le_add (Nat.mul_le_mul_left 200 vertices9) (Nat.mul_le_mul_left 6 component)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hq0) (Nat.mul_le_mul_left 20 hcreation)) (Nat.add_le_add (Nat.mul_le_mul_left 93 hsurplus) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.mul_le_mul_left 20 (Nat.zero_le d))))
      omega -splitDisjunctions

end Matmul4x4.Proofs.SparseComponentCounts
