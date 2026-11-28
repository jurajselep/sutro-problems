import Matmul4x4.Proofs.Floor449Census
import Matmul4x4.Proofs.ComponentSupply
import Matmul4x4.Proofs.ComponentLeafExclusion
namespace Matmul4x4.Proofs.Component451
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse
set_option maxHeartbeats 30000000 in
private theorem impossible {limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix : Nat}
    (h : Floor449Census.Counts limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix)
    (hlimit : limit ≤ 390)
    (code : 16*vertices + 1200 ≤ 20*n₀ + 20*m₄ + 18*prod + 20*d)
    (codeSmall : prod ≤ 38 → 16*vertices + 1205 ≤ 20*n₀ + 20*m₄ + 18*prod + 20*d)
    (component : 22*vertices + 1800 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d)
    (compSmall : prod ≤ 38 → 22*vertices + 1810 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d)
    (forbidden : ¬ ((prod=39 ∧ vertices=44 ∧ c=1) ∨ (prod=40 ∧ vertices=43 ∧ c=2))) : False := by
  have cap390 := Nat.le_trans h.hcap hlimit
  have qsplit : (q₄≤0 ∧ 0≤q₄ ∧ 96≤3*n₄+m₄ ∧ 43≤n₄+m₄) ∨
      (q₄≤1 ∧ 1≤q₄ ∧ 95≤3*n₄+m₄ ∧ 42≤n₄+m₄) ∨
      (q₄≤2 ∧ 2≤q₄ ∧ 92≤3*n₄+m₄ ∧ 39≤n₄+m₄) ∨ 3≤q₄ := by
    by_cases many : 3≤q₄
    · exact Or.inr (Or.inr (Or.inr many))
    have ov := h.overlap (by omega)
    have fin := h.finals (by omega)
    rcases (show q₄=0 ∨ q₄=1 ∨ q₄=2 by omega) with rfl|rfl|rfl <;>
      simp [TwoFinalCuts.loss] at fin <;> omega
  have psplit : (prod ≤ 38 ∧ 16*vertices + 1205 ≤ 20*n₀ + 20*m₄ + 18*prod + 20*d ∧ 22*vertices + 1810 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d) ∨ 39 ≤ prod := by
    by_cases small : prod ≤ 38
    · exact Or.inl ⟨small,codeSmall small,compSmall small⟩
    · exact Or.inr (by omega)
  have a2 : (2*H + 29 ≤ m₄ + t₀ + 2*prod) ∨ (2*H ≤ n₀ + m₄ + 4*prod + 36) := h.alt2
  have a3 : (2*H + 55 ≤ c + t₀ + 2*prod + r₉) ∨ (2*H ≤ c + n₀ + 4*prod + r₉ + 10) := h.alt3
  rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|hqa
  all_goals rcases h.alt1 with hp0|hp1
  all_goals rcases a2 with hca|hcb
  all_goals rcases a3 with hcc|hcd
  all_goals rcases h.alt4 with ⟨outside,large⟩|surplus
  all_goals rcases psplit with ⟨psmall,codeStrong,strong⟩|pbig
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add hp0 (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add hp0 (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 9 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo1) (Nat.mul_le_mul_left 9 cutHi2)))))
          omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 82 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 164 cap390) (Nat.mul_le_mul_left 144 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le c)) (Nat.mul_le_mul_left 144 hcc))) (Nat.add_le_add (Nat.mul_le_mul_left 72 surplus) (Nat.add_le_add codeStrong (Nat.mul_le_mul_left 180 cutHi10)))))
                          omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : c ≤ 1
                          · by_cases cutLo12 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo11) (Nat.mul_le_mul_left 36 cutHi12)))))
                              omega
                          · have cutHi11 : 2 ≤ c := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 4 hcc)) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutLo7) (Nat.mul_le_mul_left 7 cutHi11)))))
                            omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 40 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : c ≤ 1
                      · by_cases cutLo10 : vertices ≤ 52
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 53 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo9) (Nat.mul_le_mul_left 36 cutHi10)))))
                          omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : G ≤ 0
                        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi9 (Nat.mul_le_mul_left 4 cutLo10)))
                          omega
                        · have cutHi10 : 1 ≤ G := by omega
                          by_cases cutLo11 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 54 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi7) (Nat.mul_le_mul_left 4 cutHi11)))))
                            omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 40 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ c := by omega
                  by_cases cutLo7 : G ≤ 0
                  · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi6 (Nat.mul_le_mul_left 4 cutLo7)))
                    omega
                  · have cutHi7 : 1 ≤ G := by omega
                    by_cases cutLo8 : vertices ≤ 50
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 51 ≤ vertices := by omega
                      by_cases cutLo9 : c ≤ 1
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.mul_le_mul_left 40 cutLo9)))))
                        omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : vertices ≤ 51
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 52 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi10)))))
                          omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : G ≤ 0
              · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi4 (Nat.mul_le_mul_left 4 cutLo5)))
                omega
              · have cutHi5 : 1 ≤ G := by omega
                by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  by_cases cutLo7 : c ≤ 1
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.mul_le_mul_left 40 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : vertices ≤ 49
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 50 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi8)))))
                      omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : vertices ≤ 47
          · by_cases cutLo4 : c ≤ 1
            · by_cases cutLo5 : vertices ≤ 46
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi2) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 47 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo4) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 2 ≤ c := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo3) (Nat.mul_le_mul_left 5 cutHi4))))
              omega
          · have cutHi3 : 48 ≤ vertices := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi3)))))
            omega
  · by_cases cutLo0 : c ≤ 1
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : vertices ≤ 45
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hspill) (Nat.mul_le_mul_left 240 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve1) (Nat.mul_le_mul_left 240 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 160 h.hf9) (Nat.mul_le_mul_left 40 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 80 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 hqov) (Nat.mul_le_mul_left 117 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 225 cutHi0) (Nat.mul_le_mul_left 100 cutLo2)))))
          omega
        · have cutHi2 : 46 ≤ vertices := by omega
          by_cases cutLo3 : c ≤ 2
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hspill) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 40 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 code) (Nat.mul_le_mul_left 20 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 surplus) (Nat.mul_le_mul_left 194 pbig)) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi2) (Nat.mul_le_mul_left 65 cutLo3)))))
            omega
          · have cutHi3 : 3 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 14 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutHi3)))))
            omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 9 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo1) (Nat.mul_le_mul_left 9 cutHi2)))))
          omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap390) (Nat.mul_le_mul_left 4 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hca) (Nat.mul_le_mul_left 2 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 28 cutHi10)))))
                          omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) h.hf4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.mul_le_mul_left 5 h.hvc4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hcd) (Nat.mul_le_mul_left 4 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi9) (Nat.mul_le_mul_left 14 cutHi12)))))
                              omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 160 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : vertices ≤ 53
                      · by_cases cutLo10 : c ≤ 1
                        · by_cases cutLo11 : vertices ≤ 52
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi8) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 53 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo10) (Nat.mul_le_mul_left 36 cutHi11)))))
                            omega
                        · have cutHi10 : 2 ≤ c := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo9) (Nat.mul_le_mul_left 5 cutHi10))))
                          omega
                      · have cutHi9 : 54 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi9)))))
                        omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 160 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 51
                  · by_cases cutLo8 : c ≤ 1
                    · by_cases cutLo9 : vertices ≤ 50
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi6) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 51 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo8) (Nat.mul_le_mul_left 36 cutHi9)))))
                        omega
                    · have cutHi8 : 2 ≤ c := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo7) (Nat.mul_le_mul_left 5 cutHi8))))
                      omega
                  · have cutHi7 : 52 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 36 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 49
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 50 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : c ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 40 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ c := by omega
          by_cases cutLo3 : vertices ≤ 46
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 4 cutLo3))))
            omega
          · have cutHi3 : 47 ≤ vertices := by omega
            by_cases cutLo4 : c ≤ 1
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 2 ≤ c := by omega
              by_cases cutLo5 : G ≤ 0
              · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi4 (Nat.mul_le_mul_left 4 cutLo5)))
                omega
              · have cutHi5 : 1 ≤ G := by omega
                by_cases cutLo6 : vertices ≤ 47
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 48 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi6)))))
                  omega
  · by_cases cutLo0 : c ≤ 1
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : vertices ≤ 45
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hspill) (Nat.mul_le_mul_left 240 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve1) (Nat.mul_le_mul_left 240 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 160 h.hf9) (Nat.mul_le_mul_left 40 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 80 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 hqov) (Nat.mul_le_mul_left 117 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 225 cutHi0) (Nat.mul_le_mul_left 100 cutLo2)))))
          omega
        · have cutHi2 : 46 ≤ vertices := by omega
          by_cases cutLo3 : c ≤ 2
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hspill) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 40 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 code) (Nat.mul_le_mul_left 20 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 surplus) (Nat.mul_le_mul_left 194 pbig)) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi2) (Nat.mul_le_mul_left 65 cutLo3)))))
            omega
          · have cutHi3 : 3 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 14 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutHi3)))))
            omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 9 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo1) (Nat.mul_le_mul_left 9 cutHi2)))))
          omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap390) (Nat.mul_le_mul_left 22 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hcb) (Nat.mul_le_mul_left 20 hcc)) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 28 cutHi10)))))
                          omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : vertices ≤ 54
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 55 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 10 h.hf9)))) (Nat.add_le_add (Nat.add_le_add h.hm9 (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.mul_le_mul_left 9 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hcb) (Nat.mul_le_mul_left 8 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi9) (Nat.mul_le_mul_left 28 cutHi11)))))
                            omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 40 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 52
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 53 ≤ vertices := by omega
                        by_cases cutLo10 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 2 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 53
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 54 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) h.hf4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.mul_le_mul_left 5 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hcb) (Nat.mul_le_mul_left 4 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi12)))))
                              omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : vertices ≤ 50
                · by_cases cutLo7 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 40 cutLo7)))))
                    omega
                  · have cutHi7 : 1 ≤ c := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo6) (Nat.mul_le_mul_left 5 cutHi7))))
                    omega
                · have cutHi6 : 51 ≤ vertices := by omega
                  by_cases cutLo7 : c ≤ 1
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.mul_le_mul_left 40 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi7 (Nat.mul_le_mul_left 4 cutLo8)))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 52 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi9)))))
                        omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : G ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 160 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ G := by omega
              by_cases cutLo5 : vertices ≤ 49
              · by_cases cutLo6 : c ≤ 1
                · by_cases cutLo7 : vertices ≤ 48
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi4) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 49 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo6) (Nat.mul_le_mul_left 36 cutHi7)))))
                    omega
                · have cutHi6 : 2 ≤ c := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 5 cutHi6))))
                  omega
              · have cutHi5 : 50 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi5)))))
                omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : vertices ≤ 47
          · by_cases cutLo4 : c ≤ 1
            · by_cases cutLo5 : vertices ≤ 46
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi2) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 47 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo4) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 2 ≤ c := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo3) (Nat.mul_le_mul_left 5 cutHi4))))
              omega
          · have cutHi3 : 48 ≤ vertices := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi3)))))
            omega
  · by_cases cutLo0 : c ≤ 1
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : vertices ≤ 45
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hspill) (Nat.mul_le_mul_left 240 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve1) (Nat.mul_le_mul_left 240 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 160 h.hf9) (Nat.mul_le_mul_left 40 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 80 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 hqov) (Nat.mul_le_mul_left 117 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 225 cutHi0) (Nat.mul_le_mul_left 100 cutLo2)))))
          omega
        · have cutHi2 : 46 ≤ vertices := by omega
          by_cases cutLo3 : c ≤ 2
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hspill) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 40 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 code) (Nat.mul_le_mul_left 20 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 surplus) (Nat.mul_le_mul_left 194 pbig)) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi2) (Nat.mul_le_mul_left 65 cutLo3)))))
            omega
          · have cutHi3 : 3 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 14 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutHi3)))))
            omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 9 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo1) (Nat.mul_le_mul_left 9 cutHi2)))))
          omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          by_cases cutLo11 : prod ≤ 32
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.mul_le_mul_left 6 cutLo11)))))
                            omega
                          · have cutHi11 : 33 ≤ prod := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 14 cutHi10) (Nat.mul_le_mul_left 13 cutHi11)))))
                            omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi9) (Nat.mul_le_mul_left 14 cutHi12)))))
                              omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 40 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : c ≤ 1
                      · by_cases cutLo10 : vertices ≤ 52
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 53 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo9) (Nat.mul_le_mul_left 36 cutHi10)))))
                          omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : G ≤ 0
                        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi9 (Nat.mul_le_mul_left 4 cutLo10)))
                          omega
                        · have cutHi10 : 1 ≤ G := by omega
                          by_cases cutLo11 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 54 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi11)))))
                            omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 40 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ c := by omega
                  by_cases cutLo7 : c ≤ 1
                  · by_cases cutLo8 : vertices ≤ 50
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 51 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo7) (Nat.mul_le_mul_left 36 cutHi8)))))
                      omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi7 (Nat.mul_le_mul_left 4 cutLo8)))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 52 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi9)))))
                        omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 36 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 49
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 50 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 40 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            by_cases cutLo4 : vertices ≤ 46
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 47 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 cutHi4)))))
              omega
        · have cutHi2 : 2 ≤ c := by omega
          by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi2 (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : vertices ≤ 47
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 48 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi4)))))
              omega
  · by_cases cutLo0 : c ≤ 1
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : vertices ≤ 45
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hspill) (Nat.mul_le_mul_left 240 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve1) (Nat.mul_le_mul_left 240 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 160 h.hf9) (Nat.mul_le_mul_left 40 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 80 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 hqov) (Nat.mul_le_mul_left 117 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 225 cutHi0) (Nat.mul_le_mul_left 100 cutLo2)))))
          omega
        · have cutHi2 : 46 ≤ vertices := by omega
          by_cases cutLo3 : c ≤ 2
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hspill) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 40 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 code) (Nat.mul_le_mul_left 20 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 surplus) (Nat.mul_le_mul_left 194 pbig)) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi2) (Nat.mul_le_mul_left 65 cutLo3)))))
            omega
          · have cutHi3 : 3 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 14 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutHi3)))))
            omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : prod ≤ 40
      · by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : n₄ ≤ 26
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 2 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo2) (Nat.mul_le_mul_left 4 cutLo3)))))
            omega
          · have cutHi3 : 27 ≤ n₄ := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 60 hp0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.mul_le_mul_left 14 cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : m₄ ≤ 14
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 32 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi0) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 15 ≤ m₄ := by omega
                by_cases awayLo6 : prod ≤ 39
                · have impossible := (Nat.add_le_add hp0 awayLo6)
                  omega
                · by_cases awayHi6 : 41 ≤ prod
                  · have impossible := (Nat.add_le_add cutLo1 awayHi6)
                    omega
                  · have eqU7 : prod ≤ 40 := by omega
                    have eqL7 : 40 ≤ prod := by omega
                    by_cases awayLo7 : vertices ≤ 42
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi0)) (Nat.add_le_add cutLo1 (Nat.mul_le_mul_left 3 awayLo7)))))
                      omega
                    · by_cases awayHi7 : 44 ≤ vertices
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 3 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 awayHi7)))))
                        omega
                      · have eqU14 : vertices ≤ 43 := by omega
                        have eqL14 : 43 ≤ vertices := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.mul_le_mul_left 3 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add cutLo2 awayHi8)
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
        · have cutHi2 : 3 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.mul_le_mul_left 3 cutHi2)))
          omega
      · have cutHi1 : 41 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 60 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hreserve0) (Nat.mul_le_mul_left 45 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap390) (Nat.mul_le_mul_left 78 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hl9) (Nat.mul_le_mul_left 48 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 90 (Nat.zero_le d)) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 19 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 97 cutHi0) (Nat.mul_le_mul_left 119 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : prod ≤ 40
      · by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : n₄ ≤ 26
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 2 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo2) (Nat.mul_le_mul_left 4 cutLo3)))))
            omega
          · have cutHi3 : 27 ≤ n₄ := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 60 hp0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.mul_le_mul_left 14 cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : m₄ ≤ 14
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 32 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi0) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 15 ≤ m₄ := by omega
                by_cases awayLo6 : prod ≤ 39
                · have impossible := (Nat.add_le_add hp0 awayLo6)
                  omega
                · by_cases awayHi6 : 41 ≤ prod
                  · have impossible := (Nat.add_le_add cutLo1 awayHi6)
                    omega
                  · have eqU7 : prod ≤ 40 := by omega
                    have eqL7 : 40 ≤ prod := by omega
                    by_cases awayLo7 : vertices ≤ 42
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi0)) (Nat.add_le_add cutLo1 (Nat.mul_le_mul_left 3 awayLo7)))))
                      omega
                    · by_cases awayHi7 : 44 ≤ vertices
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 3 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 awayHi7)))))
                        omega
                      · have eqU14 : vertices ≤ 43 := by omega
                        have eqL14 : 43 ≤ vertices := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.mul_le_mul_left 3 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add cutLo2 awayHi8)
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
        · have cutHi2 : 3 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.mul_le_mul_left 3 cutHi2)))
          omega
      · have cutHi1 : 41 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 60 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hreserve0) (Nat.mul_le_mul_left 45 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap390) (Nat.mul_le_mul_left 78 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hl9) (Nat.mul_le_mul_left 48 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 90 (Nat.zero_le d)) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 19 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 97 cutHi0) (Nat.mul_le_mul_left 119 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : m₄ ≤ 14
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 32 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi1) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 15 ≤ m₄ := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · by_cases cutLo5 : n₄ ≤ 26
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 2 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo2) (Nat.mul_le_mul_left 4 cutLo5)))))
                omega
              · have cutHi5 : 27 ≤ n₄ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 60 hp0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 14 cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo4) (Nat.mul_le_mul_left 20 cutHi5)))))
                omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases awayLo5 : prod ≤ 39
              · have impossible := (Nat.add_le_add hp0 awayLo5)
                omega
              · by_cases awayHi5 : 41 ≤ prod
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo2) (Nat.mul_le_mul_left 5 awayHi5)))))
                  omega
                · have eqU7 : prod ≤ 40 := by omega
                  have eqL7 : 40 ≤ prod := by omega
                  by_cases awayLo6 : vertices ≤ 42
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi1)) (Nat.add_le_add eqU7 (Nat.mul_le_mul_left 3 awayLo6)))))
                    omega
                  · by_cases awayHi6 : 44 ≤ vertices
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 3 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 awayHi6)))))
                      omega
                    · have eqU14 : vertices ≤ 43 := by omega
                      have eqL14 : 43 ≤ vertices := by omega
                      by_cases awayLo7 : c ≤ 1
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi1) (Nat.mul_le_mul_left 3 awayLo7)))))
                        omega
                      · by_cases awayHi7 : 3 ≤ c
                        · have impossible := (Nat.add_le_add cutLo2 awayHi7)
                          omega
                        · have eqU0 : c ≤ 2 := by omega
                          have eqL0 : 2 ≤ c := by omega
                          by_cases cutLo8 : n₄ ≤ 26
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hf9) h.hv9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqov) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutHi4) (Nat.add_le_add eqL14 (Nat.mul_le_mul_left 8 cutLo8)))))
                            omega
                          · have cutHi8 : 27 ≤ n₄ := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
        · have cutHi2 : 3 ≤ c := by omega
          by_cases cutLo3 : prod ≤ 40
          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 41 ≤ prod := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi1) (Nat.mul_le_mul_left 5 cutHi3)))))
            omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : m₄ ≤ 14
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 32 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi1) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 15 ≤ m₄ := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · by_cases cutLo5 : m₄ ≤ 15
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 92 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.mul_le_mul_left 32 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hI) (Nat.mul_le_mul_left 16 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 32 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.mul_le_mul_left 32 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 110 hp0) (Nat.mul_le_mul_left 80 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo4) (Nat.mul_le_mul_left 60 cutLo5)))))
                omega
              · have cutHi5 : 16 ≤ m₄ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hspill) (Nat.mul_le_mul_left 6 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.mul_le_mul_left 6 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 6 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hp0) (Nat.mul_le_mul_left 6 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 9 cutLo2) (Nat.mul_le_mul_left 4 cutHi5)))))
                omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases awayLo5 : prod ≤ 39
              · have impossible := (Nat.add_le_add hp0 awayLo5)
                omega
              · by_cases awayHi5 : 41 ≤ prod
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo2) (Nat.mul_le_mul_left 5 awayHi5)))))
                  omega
                · have eqU7 : prod ≤ 40 := by omega
                  have eqL7 : 40 ≤ prod := by omega
                  by_cases awayLo6 : vertices ≤ 42
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi1)) (Nat.add_le_add eqU7 (Nat.mul_le_mul_left 3 awayLo6)))))
                    omega
                  · by_cases awayHi6 : 44 ≤ vertices
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 3 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 awayHi6)))))
                      omega
                    · have eqU14 : vertices ≤ 43 := by omega
                      have eqL14 : 43 ≤ vertices := by omega
                      by_cases awayLo7 : c ≤ 1
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi1) (Nat.mul_le_mul_left 3 awayLo7)))))
                        omega
                      · by_cases awayHi7 : 3 ≤ c
                        · have impossible := (Nat.add_le_add cutLo2 awayHi7)
                          omega
                        · have eqU0 : c ≤ 2 := by omega
                          have eqL0 : 2 ≤ c := by omega
                          by_cases cutLo8 : n₄ ≤ 26
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hf9) h.hv9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqov) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutHi4) (Nat.add_le_add eqL14 (Nat.mul_le_mul_left 8 cutLo8)))))
                            omega
                          · have cutHi8 : 27 ≤ n₄ := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
        · have cutHi2 : 3 ≤ c := by omega
          by_cases cutLo3 : prod ≤ 40
          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 41 ≤ prod := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi1) (Nat.mul_le_mul_left 5 cutHi3)))))
            omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : n₄ ≤ 26
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hI) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqov))) (Nat.add_le_add (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi2) (Nat.mul_le_mul_left 8 cutLo3)))))
            omega
          · have cutHi3 : 27 ≤ n₄ := by omega
            by_cases awayLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 awayLo4))))
              omega
            · by_cases awayHi4 : 41 ≤ prod
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo0) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 40 awayHi4)))))
                omega
              · have eqU7 : prod ≤ 40 := by omega
                have eqL7 : 40 ≤ prod := by omega
                by_cases cutLo5 : m₄ ≤ 14
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 eqL7) (Nat.mul_le_mul_left 20 cutLo5)))))
                  omega
                · have cutHi5 : 15 ≤ m₄ := by omega
                  by_cases cutLo6 : n₀ ≤ 43
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 50 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 14 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 cutHi2) (Nat.mul_le_mul_left 20 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 28 eqU7) (Nat.mul_le_mul_left 20 cutLo6)))))
                    omega
                  · have cutHi6 : 44 ≤ n₀ := by omega
                    by_cases awayLo7 : vertices ≤ 42
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi2)) (Nat.add_le_add eqU7 (Nat.mul_le_mul_left 3 awayLo7)))))
                      omega
                    · by_cases awayHi7 : 44 ≤ vertices
                      · have impossible := (Nat.add_le_add cutLo1 awayHi7)
                        omega
                      · have eqU14 : vertices ≤ 43 := by omega
                        have eqL14 : 43 ≤ vertices := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 5 eqL7) (Nat.mul_le_mul_left 3 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 eqU7) (Nat.mul_le_mul_left 3 awayHi8)))
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : n₄ ≤ 27
            · by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : r₉ ≤ 35
                · by_cases cutLo7 : prod ≤ 39
                  · by_cases cutLo8 : n₀ ≤ 44
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hspill) (Nat.mul_le_mul_left 8 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 8 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 8 hqfinal) outside)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 cutHi2) (Nat.mul_le_mul_left 13 cutLo5)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo6) (Nat.mul_le_mul_left 8 cutLo8)))))
                      omega
                    · have cutHi8 : 45 ≤ n₀ := by omega
                      by_cases cutLo9 : q₁ ≤ 36
                      · by_cases cutLo10 : n₀ ≤ 45
                        · by_cases cutLo11 : t₀ ≤ 194
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) outside)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 large) (Nat.mul_le_mul_left 7 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo6) (Nat.mul_le_mul_left 6 cutLo11))))
                            omega
                          · have cutHi11 : 195 ≤ t₀ := by omega
                            by_cases cutLo12 : d ≤ 0
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) cutLo5)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo6) (Nat.mul_le_mul_left 4 cutLo7)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo10) (Nat.mul_le_mul_left 2 cutLo12))))
                              omega
                            · have cutHi12 : 1 ≤ d := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo9) (Nat.mul_le_mul_left 2 cutHi12)))
                              omega
                        · have cutHi10 : 46 ≤ n₀ := by omega
                          by_cases cutLo11 : n₁ ≤ 30
                          · by_cases cutLo12 : t₀ ≤ 195
                            · by_cases awayLo13 : prod ≤ 38
                              · have impossible := (Nat.add_le_add large awayLo13)
                                omega
                              · by_cases awayHi13 : 40 ≤ prod
                                · have impossible := (Nat.add_le_add cutLo7 awayHi13)
                                  omega
                                · have eqU7 : prod ≤ 39 := by omega
                                  have eqL7 : 39 ≤ prod := by omega
                                  by_cases awayLo14 : vertices ≤ 43
                                  · have impossible := (Nat.add_le_add cutHi1 awayLo14)
                                    omega
                                  · by_cases awayHi14 : 45 ≤ vertices
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hreserve0) (Nat.mul_le_mul_left 3 h.hv9)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 5 large) cutHi2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo6) (Nat.mul_le_mul_left 3 cutHi10)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo11) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo12) (Nat.mul_le_mul_left 3 awayHi14)))))
                                      omega
                                    · have eqU14 : vertices ≤ 44 := by omega
                                      have eqL14 : 44 ≤ vertices := by omega
                                      by_cases awayLo15 : c ≤ 0
                                      · have impossible := (Nat.add_le_add h.hc4 (Nat.add_le_add cutLo4 awayLo15))
                                        omega
                                      · by_cases awayHi15 : 2 ≤ c
                                        · have impossible := (Nat.add_le_add cutLo5 awayHi15)
                                          omega
                                        · have eqU0 : c ≤ 1 := by omega
                                          have eqL0 : 1 ≤ c := by omega
                                          exact forbidden (Or.inl ⟨by omega, by omega, by omega⟩)
                            · have cutHi12 : 196 ≤ t₀ := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.add_le_add h.hI h.hf9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.mul_le_mul_left 4 cutHi12)))))
                              omega
                          · have cutHi11 : 31 ≤ n₁ := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hspill) (Nat.mul_le_mul_left 6 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 3 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi3) (Nat.mul_le_mul_left 6 cutHi11)))))
                            omega
                      · have cutHi9 : 37 ≤ q₁ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi9)))))
                        omega
                  · have cutHi7 : 40 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 72 cutHi7)))))
                    omega
                · have cutHi6 : 36 ≤ r₉ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1))) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi3) (Nat.mul_le_mul_left 60 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : prod ≤ 39
                · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi5) (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 40 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 90 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hI) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.mul_le_mul_left 3 code)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 35 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 cutHi1) (Nat.mul_le_mul_left 65 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi3) (Nat.mul_le_mul_left 136 cutHi6)))))
                  omega
            · have cutHi4 : 28 ≤ n₄ := by omega
              by_cases cutLo5 : d ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 20 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 large) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.mul_le_mul_left 20 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi4) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ d := by omega
                by_cases cutLo6 : q₁ ≤ 36
                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.mul_le_mul_left 2 cutLo6)))
                  omega
                · have cutHi6 : 37 ≤ q₁ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi6)))))
                  omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hc4) (Nat.mul_le_mul_left 164 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 82 h.hreserve1) (Nat.mul_le_mul_left 164 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le c)) (Nat.mul_le_mul_left 144 hca))) (Nat.add_le_add (Nat.mul_le_mul_left 72 surplus) (Nat.add_le_add codeStrong (Nat.mul_le_mul_left 180 cutHi10)))))
                          omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : c ≤ 1
                          · by_cases cutLo12 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo11) (Nat.mul_le_mul_left 36 cutHi12)))))
                              omega
                          · have cutHi11 : 2 ≤ c := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 4 hca)) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutLo7) (Nat.mul_le_mul_left 7 cutHi11)))))
                            omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 40 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 52
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 53 ≤ vertices := by omega
                        by_cases cutLo10 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 2 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 53
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 54 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi7) (Nat.mul_le_mul_left 4 cutHi12)))))
                              omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 40 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ c := by omega
                  by_cases cutLo7 : G ≤ 0
                  · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi6 (Nat.mul_le_mul_left 4 cutLo7)))
                    omega
                  · have cutHi7 : 1 ≤ G := by omega
                    by_cases cutLo8 : vertices ≤ 50
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 51 ≤ vertices := by omega
                      by_cases cutLo9 : c ≤ 1
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.mul_le_mul_left 40 cutLo9)))))
                        omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : vertices ≤ 51
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 52 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi10)))))
                          omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : G ≤ 0
              · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi4 (Nat.mul_le_mul_left 4 cutLo5)))
                omega
              · have cutHi5 : 1 ≤ G := by omega
                by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  by_cases cutLo7 : c ≤ 1
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.mul_le_mul_left 40 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : vertices ≤ 49
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 50 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi8)))))
                      omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : vertices ≤ 47
          · by_cases cutLo4 : c ≤ 1
            · by_cases cutLo5 : vertices ≤ 46
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi2) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 47 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo4) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 2 ≤ c := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo3) (Nat.mul_le_mul_left 5 cutHi4))))
              omega
          · have cutHi3 : 48 ≤ vertices := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi3)))))
            omega
  · by_cases cutLo0 : c ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ c := by omega
      by_cases cutLo1 : vertices ≤ 45
      · by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : prod ≤ 39
            · by_cases cutLo5 : vertices ≤ 44
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 45 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo2) (Nat.mul_le_mul_left 10 cutHi4)))))
              omega
        · have cutHi2 : 2 ≤ c := by omega
          by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi2 (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 8 cutLo4))))
              omega
            · have cutHi4 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 cutHi4)))))
              omega
      · have cutHi1 : 46 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : c ≤ 2
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 40 cutLo3)))))
            omega
          · have cutHi3 : 3 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 14 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutHi3)))))
            omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : n₄ ≤ 26
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hI) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqov))) (Nat.add_le_add (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi2) (Nat.mul_le_mul_left 8 cutLo3)))))
            omega
          · have cutHi3 : 27 ≤ n₄ := by omega
            by_cases awayLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 awayLo4))))
              omega
            · by_cases awayHi4 : 41 ≤ prod
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo0) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 40 awayHi4)))))
                omega
              · have eqU7 : prod ≤ 40 := by omega
                have eqL7 : 40 ≤ prod := by omega
                by_cases cutLo5 : m₄ ≤ 14
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 eqL7) (Nat.mul_le_mul_left 20 cutLo5)))))
                  omega
                · have cutHi5 : 15 ≤ m₄ := by omega
                  by_cases awayLo6 : vertices ≤ 42
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi2)) (Nat.add_le_add eqU7 (Nat.mul_le_mul_left 3 awayLo6)))))
                    omega
                  · by_cases awayHi6 : 44 ≤ vertices
                    · have impossible := (Nat.add_le_add cutLo1 awayHi6)
                      omega
                    · have eqU14 : vertices ≤ 43 := by omega
                      have eqL14 : 43 ≤ vertices := by omega
                      by_cases cutLo7 : t₀ ≤ 195
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 50 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 14 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 cutHi2) (Nat.mul_le_mul_left 20 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 32 eqL7) (Nat.mul_le_mul_left 20 cutLo7)))))
                        omega
                      · have cutHi7 : 196 ≤ t₀ := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 5 eqL7) (Nat.mul_le_mul_left 3 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 eqU7) (Nat.mul_le_mul_left 3 awayHi8)))
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : n₄ ≤ 27
            · by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : r₉ ≤ 35
                · by_cases cutLo7 : prod ≤ 39
                  · by_cases awayLo8 : prod ≤ 38
                    · have impossible := (Nat.add_le_add large awayLo8)
                      omega
                    · by_cases awayHi8 : 40 ≤ prod
                      · have impossible := (Nat.add_le_add cutLo7 awayHi8)
                        omega
                      · have eqU7 : prod ≤ 39 := by omega
                        have eqL7 : 39 ≤ prod := by omega
                        by_cases awayLo9 : vertices ≤ 43
                        · have impossible := (Nat.add_le_add cutHi1 awayLo9)
                          omega
                        · by_cases awayHi9 : 45 ≤ vertices
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.mul_le_mul_left 40 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 56 large) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 108 awayHi9)))))
                            omega
                          · have eqU14 : vertices ≤ 44 := by omega
                            have eqL14 : 44 ≤ vertices := by omega
                            by_cases awayLo10 : c ≤ 0
                            · have impossible := (Nat.add_le_add h.hc4 (Nat.add_le_add cutLo4 awayLo10))
                              omega
                            · by_cases awayHi10 : 2 ≤ c
                              · have impossible := (Nat.add_le_add cutLo5 awayHi10)
                                omega
                              · have eqU0 : c ≤ 1 := by omega
                                have eqL0 : 1 ≤ c := by omega
                                exact forbidden (Or.inl ⟨by omega, by omega, by omega⟩)
                  · have cutHi7 : 40 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 72 cutHi7)))))
                    omega
                · have cutHi6 : 36 ≤ r₉ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1))) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi3) (Nat.mul_le_mul_left 60 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : prod ≤ 39
                · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi5) (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 40 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 90 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hI) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.mul_le_mul_left 3 code)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 35 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 cutHi1) (Nat.mul_le_mul_left 65 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi3) (Nat.mul_le_mul_left 136 cutHi6)))))
                  omega
            · have cutHi4 : 28 ≤ n₄ := by omega
              by_cases cutLo5 : d ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 20 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 large) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.mul_le_mul_left 20 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi4) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ d := by omega
                by_cases cutLo6 : q₁ ≤ 36
                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.mul_le_mul_left 2 cutLo6)))
                  omega
                · have cutHi6 : 37 ≤ q₁ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi6)))))
                  omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap390) (Nat.mul_le_mul_left 4 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hca) (Nat.mul_le_mul_left 2 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 28 cutHi10)))))
                          omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi9) (Nat.mul_le_mul_left 14 cutHi12)))))
                              omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 160 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : vertices ≤ 53
                      · by_cases cutLo10 : c ≤ 1
                        · by_cases cutLo11 : vertices ≤ 52
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi8) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 53 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo10) (Nat.mul_le_mul_left 36 cutHi11)))))
                            omega
                        · have cutHi10 : 2 ≤ c := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo9) (Nat.mul_le_mul_left 5 cutHi10))))
                          omega
                      · have cutHi9 : 54 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi9)))))
                        omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 160 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 51
                  · by_cases cutLo8 : c ≤ 1
                    · by_cases cutLo9 : vertices ≤ 50
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi6) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 51 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo8) (Nat.mul_le_mul_left 36 cutHi9)))))
                        omega
                    · have cutHi8 : 2 ≤ c := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo7) (Nat.mul_le_mul_left 5 cutHi8))))
                      omega
                  · have cutHi7 : 52 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 36 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 49
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 50 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : c ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 40 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ c := by omega
          by_cases cutLo3 : c ≤ 1
          · by_cases cutLo4 : vertices ≤ 46
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 47 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo3) (Nat.mul_le_mul_left 36 cutHi4)))))
              omega
          · have cutHi3 : 2 ≤ c := by omega
            by_cases cutLo4 : G ≤ 0
            · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi3 (Nat.mul_le_mul_left 4 cutLo4)))
              omega
            · have cutHi4 : 1 ≤ G := by omega
              by_cases cutLo5 : vertices ≤ 47
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi3) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 48 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi5)))))
                omega
  · by_cases cutLo0 : c ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ c := by omega
      by_cases cutLo1 : vertices ≤ 45
      · by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : prod ≤ 39
            · by_cases cutLo5 : vertices ≤ 44
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 45 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo2) (Nat.mul_le_mul_left 10 cutHi4)))))
              omega
        · have cutHi2 : 2 ≤ c := by omega
          by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi2 (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 8 cutLo4))))
              omega
            · have cutHi4 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 cutHi4)))))
              omega
      · have cutHi1 : 46 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : c ≤ 2
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 40 cutLo3)))))
            omega
          · have cutHi3 : 3 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 14 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutHi3)))))
            omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : n₄ ≤ 26
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hI) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqov))) (Nat.add_le_add (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi2) (Nat.mul_le_mul_left 8 cutLo3)))))
            omega
          · have cutHi3 : 27 ≤ n₄ := by omega
            by_cases awayLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 awayLo4))))
              omega
            · by_cases awayHi4 : 41 ≤ prod
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo0) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 40 awayHi4)))))
                omega
              · have eqU7 : prod ≤ 40 := by omega
                have eqL7 : 40 ≤ prod := by omega
                by_cases cutLo5 : m₄ ≤ 14
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 eqL7) (Nat.mul_le_mul_left 20 cutLo5)))))
                  omega
                · have cutHi5 : 15 ≤ m₄ := by omega
                  by_cases cutLo6 : n₀ ≤ 43
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 50 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 14 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 cutHi2) (Nat.mul_le_mul_left 20 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 28 eqU7) (Nat.mul_le_mul_left 20 cutLo6)))))
                    omega
                  · have cutHi6 : 44 ≤ n₀ := by omega
                    by_cases awayLo7 : vertices ≤ 42
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi2)) (Nat.add_le_add eqU7 (Nat.mul_le_mul_left 3 awayLo7)))))
                      omega
                    · by_cases awayHi7 : 44 ≤ vertices
                      · have impossible := (Nat.add_le_add cutLo1 awayHi7)
                        omega
                      · have eqU14 : vertices ≤ 43 := by omega
                        have eqL14 : 43 ≤ vertices := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 5 eqL7) (Nat.mul_le_mul_left 3 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 eqU7) (Nat.mul_le_mul_left 3 awayHi8)))
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : n₄ ≤ 27
            · by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : r₉ ≤ 35
                · by_cases cutLo7 : prod ≤ 39
                  · by_cases cutLo8 : n₀ ≤ 44
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hspill) (Nat.mul_le_mul_left 8 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 8 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 8 hqfinal) outside)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 cutHi2) (Nat.mul_le_mul_left 13 cutLo5)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo6) (Nat.mul_le_mul_left 8 cutLo8)))))
                      omega
                    · have cutHi8 : 45 ≤ n₀ := by omega
                      by_cases cutLo9 : q₁ ≤ 36
                      · by_cases cutLo10 : n₀ ≤ 45
                        · by_cases cutLo11 : t₀ ≤ 194
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) outside)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 large) (Nat.mul_le_mul_left 7 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo6) (Nat.mul_le_mul_left 6 cutLo11))))
                            omega
                          · have cutHi11 : 195 ≤ t₀ := by omega
                            by_cases cutLo12 : d ≤ 0
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) cutLo5)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo6) (Nat.mul_le_mul_left 4 cutLo7)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo10) (Nat.mul_le_mul_left 2 cutLo12))))
                              omega
                            · have cutHi12 : 1 ≤ d := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo9) (Nat.mul_le_mul_left 2 cutHi12)))
                              omega
                        · have cutHi10 : 46 ≤ n₀ := by omega
                          by_cases cutLo11 : n₁ ≤ 30
                          · by_cases cutLo12 : t₀ ≤ 195
                            · by_cases awayLo13 : prod ≤ 38
                              · have impossible := (Nat.add_le_add large awayLo13)
                                omega
                              · by_cases awayHi13 : 40 ≤ prod
                                · have impossible := (Nat.add_le_add cutLo7 awayHi13)
                                  omega
                                · have eqU7 : prod ≤ 39 := by omega
                                  have eqL7 : 39 ≤ prod := by omega
                                  by_cases awayLo14 : vertices ≤ 43
                                  · have impossible := (Nat.add_le_add cutHi1 awayLo14)
                                    omega
                                  · by_cases awayHi14 : 45 ≤ vertices
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hreserve0) (Nat.mul_le_mul_left 3 h.hv9)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 5 large) cutHi2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo6) (Nat.mul_le_mul_left 3 cutHi10)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo11) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo12) (Nat.mul_le_mul_left 3 awayHi14)))))
                                      omega
                                    · have eqU14 : vertices ≤ 44 := by omega
                                      have eqL14 : 44 ≤ vertices := by omega
                                      by_cases awayLo15 : c ≤ 0
                                      · have impossible := (Nat.add_le_add h.hc4 (Nat.add_le_add cutLo4 awayLo15))
                                        omega
                                      · by_cases awayHi15 : 2 ≤ c
                                        · have impossible := (Nat.add_le_add cutLo5 awayHi15)
                                          omega
                                        · have eqU0 : c ≤ 1 := by omega
                                          have eqL0 : 1 ≤ c := by omega
                                          exact forbidden (Or.inl ⟨by omega, by omega, by omega⟩)
                            · have cutHi12 : 196 ≤ t₀ := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.add_le_add h.hI h.hf9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.mul_le_mul_left 4 cutHi12)))))
                              omega
                          · have cutHi11 : 31 ≤ n₁ := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hspill) (Nat.mul_le_mul_left 6 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 3 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi3) (Nat.mul_le_mul_left 6 cutHi11)))))
                            omega
                      · have cutHi9 : 37 ≤ q₁ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi9)))))
                        omega
                  · have cutHi7 : 40 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 72 cutHi7)))))
                    omega
                · have cutHi6 : 36 ≤ r₉ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1))) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi3) (Nat.mul_le_mul_left 60 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : prod ≤ 39
                · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi5) (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 40 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 90 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hI) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.mul_le_mul_left 3 code)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 35 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 cutHi1) (Nat.mul_le_mul_left 65 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi3) (Nat.mul_le_mul_left 136 cutHi6)))))
                  omega
            · have cutHi4 : 28 ≤ n₄ := by omega
              by_cases cutLo5 : d ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 20 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 large) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.mul_le_mul_left 20 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi4) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ d := by omega
                by_cases cutLo6 : q₁ ≤ 36
                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.mul_le_mul_left 2 cutLo6)))
                  omega
                · have cutHi6 : 37 ≤ q₁ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi6)))))
                  omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap390) (Nat.mul_le_mul_left 22 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hcb) (Nat.mul_le_mul_left 20 hcc)) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 28 cutHi10)))))
                          omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : vertices ≤ 54
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 55 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 5 h.hf4)))) (Nat.add_le_add (Nat.add_le_add h.hf9 (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv9) (Nat.mul_le_mul_left 5 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hcb) (Nat.mul_le_mul_left 4 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi9) (Nat.mul_le_mul_left 14 cutHi11)))))
                            omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 40 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 52
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 53 ≤ vertices := by omega
                        by_cases cutLo10 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 2 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 53
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 54 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hv9) (Nat.mul_le_mul_left 2 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hcb) (Nat.mul_le_mul_left 4 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi12)))))
                              omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : vertices ≤ 50
                · by_cases cutLo7 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 40 cutLo7)))))
                    omega
                  · have cutHi7 : 1 ≤ c := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo6) (Nat.mul_le_mul_left 5 cutHi7))))
                    omega
                · have cutHi6 : 51 ≤ vertices := by omega
                  by_cases cutLo7 : c ≤ 1
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.mul_le_mul_left 40 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi7 (Nat.mul_le_mul_left 4 cutLo8)))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 52 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi9)))))
                        omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : G ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 160 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ G := by omega
              by_cases cutLo5 : vertices ≤ 49
              · by_cases cutLo6 : c ≤ 1
                · by_cases cutLo7 : vertices ≤ 48
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi4) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 49 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo6) (Nat.mul_le_mul_left 36 cutHi7)))))
                    omega
                · have cutHi6 : 2 ≤ c := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 5 cutHi6))))
                  omega
              · have cutHi5 : 50 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi5)))))
                omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : vertices ≤ 47
          · by_cases cutLo4 : c ≤ 1
            · by_cases cutLo5 : vertices ≤ 46
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi2) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 47 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo4) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 2 ≤ c := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo3) (Nat.mul_le_mul_left 5 cutHi4))))
              omega
          · have cutHi3 : 48 ≤ vertices := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi3)))))
            omega
  · by_cases cutLo0 : c ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ c := by omega
      by_cases cutLo1 : vertices ≤ 45
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo2)))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : c ≤ 1
          · by_cases cutLo4 : prod ≤ 39
            · by_cases cutLo5 : vertices ≤ 44
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 45 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo3) (Nat.mul_le_mul_left 36 cutHi5)))))
                omega
            · have cutHi4 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo3) (Nat.mul_le_mul_left 10 cutHi4)))))
              omega
          · have cutHi3 : 2 ≤ c := by omega
            by_cases cutLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi3) (Nat.mul_le_mul_left 8 cutLo4))))
              omega
            · have cutHi4 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 cutHi4)))))
              omega
      · have cutHi1 : 46 ≤ vertices := by omega
        by_cases cutLo2 : vertices ≤ 46
        · by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : c ≤ 2
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 3 ≤ c := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hspill) (Nat.mul_le_mul_left 240 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve1) (Nat.mul_le_mul_left 240 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 160 h.hf9) (Nat.mul_le_mul_left 40 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 80 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 hqov) (Nat.mul_le_mul_left 117 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 100 cutLo2) (Nat.mul_le_mul_left 225 cutHi4)))))
              omega
        · have cutHi2 : 47 ≤ vertices := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 12 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hv9) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 8 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 53 pbig) (Nat.mul_le_mul_left 24 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : n₄ ≤ 26
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hI) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqov))) (Nat.add_le_add (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi2) (Nat.mul_le_mul_left 8 cutLo3)))))
            omega
          · have cutHi3 : 27 ≤ n₄ := by omega
            by_cases awayLo4 : prod ≤ 39
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 awayLo4))))
              omega
            · by_cases awayHi4 : 41 ≤ prod
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo0) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 40 awayHi4)))))
                omega
              · have eqU7 : prod ≤ 40 := by omega
                have eqL7 : 40 ≤ prod := by omega
                by_cases cutLo5 : m₄ ≤ 14
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 eqL7) (Nat.mul_le_mul_left 20 cutLo5)))))
                  omega
                · have cutHi5 : 15 ≤ m₄ := by omega
                  by_cases awayLo6 : vertices ≤ 42
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutHi2)) (Nat.add_le_add eqU7 (Nat.mul_le_mul_left 3 awayLo6)))))
                    omega
                  · by_cases awayHi6 : 44 ≤ vertices
                    · have impossible := (Nat.add_le_add cutLo1 awayHi6)
                      omega
                    · have eqU14 : vertices ≤ 43 := by omega
                      have eqL14 : 43 ≤ vertices := by omega
                      by_cases cutLo7 : t₀ ≤ 195
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 50 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 14 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 cutHi2) (Nat.mul_le_mul_left 20 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 32 eqL7) (Nat.mul_le_mul_left 20 cutLo7)))))
                        omega
                      · have cutHi7 : 196 ≤ t₀ := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 5 eqL7) (Nat.mul_le_mul_left 3 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 eqU7) (Nat.mul_le_mul_left 3 awayHi8)))
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : m₄ ≤ 15
            · by_cases cutLo5 : n₄ ≤ 27
              · by_cases cutLo6 : n₁ ≤ 30
                · by_cases cutLo7 : vertices ≤ 44
                  · by_cases cutLo8 : prod ≤ 39
                    · by_cases cutLo9 : n₀ ≤ 45
                      · by_cases cutLo10 : t₀ ≤ 194
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add code (Nat.mul_le_mul_left 42 large))) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo4) (Nat.mul_le_mul_left 20 cutLo10))))
                          omega
                        · have cutHi10 : 195 ≤ t₀ := by omega
                          by_cases cutLo11 : q₁ ≤ 36
                          · by_cases cutLo12 : d ≤ 0
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)))) (Nat.add_le_add (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi3))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo8) (Nat.mul_le_mul_left 2 cutLo9)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi10) (Nat.mul_le_mul_left 2 cutLo12)))))
                              omega
                            · have cutHi12 : 1 ≤ d := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo11) (Nat.mul_le_mul_left 2 cutHi12)))
                              omega
                          · have cutHi11 : 37 ≤ q₁ := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi11)))))
                            omega
                      · have cutHi9 : 46 ≤ n₀ := by omega
                        by_cases cutLo10 : t₀ ≤ 195
                        · by_cases awayLo11 : prod ≤ 38
                          · have impossible := (Nat.add_le_add large awayLo11)
                            omega
                          · by_cases awayHi11 : 40 ≤ prod
                            · have impossible := (Nat.add_le_add cutLo8 awayHi11)
                              omega
                            · have eqU7 : prod ≤ 39 := by omega
                              have eqL7 : 39 ≤ prod := by omega
                              by_cases awayLo12 : vertices ≤ 43
                              · have impossible := (Nat.add_le_add cutHi1 awayLo12)
                                omega
                              · by_cases awayHi12 : 45 ≤ vertices
                                · have impossible := (Nat.add_le_add cutLo7 awayHi12)
                                  omega
                                · have eqU14 : vertices ≤ 44 := by omega
                                  have eqL14 : 44 ≤ vertices := by omega
                                  by_cases awayLo13 : c ≤ 0
                                  · have impossible := (Nat.add_le_add h.hc4 (Nat.add_le_add cutLo5 awayLo13))
                                    omega
                                  · by_cases awayHi13 : 2 ≤ c
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo8) (Nat.mul_le_mul_left 3 awayHi13)))
                                      omega
                                    · have eqU0 : c ≤ 1 := by omega
                                      have eqL0 : 1 ≤ c := by omega
                                      exact forbidden (Or.inl ⟨by omega, by omega, by omega⟩)
                        · have cutHi10 : 196 ≤ t₀ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.add_le_add h.hI h.hf9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.mul_le_mul_left 4 cutHi10)))))
                          omega
                    · have cutHi8 : 40 ≤ prod := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.mul_le_mul_left 30 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 108 cutHi1))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo4) (Nat.mul_le_mul_left 136 cutHi8)))))
                      omega
                  · have cutHi7 : 45 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.mul_le_mul_left 40 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 56 large) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 108 cutHi7)))))
                    omega
                · have cutHi6 : 31 ≤ n₁ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hspill) (Nat.mul_le_mul_left 6 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 3 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi3) (Nat.mul_le_mul_left 6 cutHi6)))))
                  omega
              · have cutHi5 : 28 ≤ n₄ := by omega
                by_cases cutLo6 : d ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 20 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 large) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.mul_le_mul_left 20 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi5) (Nat.mul_le_mul_left 20 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ d := by omega
                  by_cases cutLo7 : q₁ ≤ 36
                  · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi6) (Nat.mul_le_mul_left 2 cutLo7)))
                    omega
                  · have cutHi7 : 37 ≤ q₁ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 2 cutHi7)))))
                    omega
            · have cutHi4 : 16 ≤ m₄ := by omega
              by_cases cutLo5 : c ≤ 2
              · by_cases cutLo6 : c ≤ 1
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 cutLo6)))))
                  omega
                · have cutHi6 : 2 ≤ c := by omega
                  by_cases cutLo7 : prod ≤ 39
                  · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi6) (Nat.mul_le_mul_left 4 cutLo7)))
                    omega
                  · have cutHi7 : 40 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 36 cutHi1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 35 cutLo5) (Nat.mul_le_mul_left 92 cutHi7)))))
                    omega
              · have cutHi5 : 3 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hspill) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve1) (Nat.mul_le_mul_left 120 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hI) (Nat.mul_le_mul_left 20 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hv9) (Nat.mul_le_mul_left 40 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 4 code) (Nat.mul_le_mul_left 40 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 97 outside) (Nat.mul_le_mul_left 144 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 137 cutHi2) (Nat.mul_le_mul_left 151 cutHi5)))))
                omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutLo0))))
      omega
    · have cutHi0 : 46 ≤ vertices := by omega
      by_cases cutLo1 : prod ≤ 37
      · by_cases cutLo2 : vertices ≤ 47
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.mul_le_mul_left 4 cutLo2))))
          omega
        · have cutHi2 : 48 ≤ vertices := by omega
          by_cases cutLo3 : prod ≤ 36
          · by_cases cutLo4 : vertices ≤ 49
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 50 ≤ vertices := by omega
              by_cases cutLo5 : prod ≤ 35
              · by_cases cutLo6 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      by_cases cutLo9 : prod ≤ 33
                      · by_cases cutLo10 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 56 ≤ vertices := by omega
                          by_cases cutLo11 : prod ≤ 32
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.mul_le_mul_left 6 cutLo11)))))
                            omega
                          · have cutHi11 : 33 ≤ prod := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 14 cutHi10) (Nat.mul_le_mul_left 13 cutHi11)))))
                            omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi9) (Nat.mul_le_mul_left 40 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          by_cases cutLo11 : G ≤ 0
                          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi10 (Nat.mul_le_mul_left 4 cutLo11)))
                            omega
                          · have cutHi11 : 1 ≤ G := by omega
                            by_cases cutLo12 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi10) (Nat.mul_le_mul_left 4 cutLo12))))
                              omega
                            · have cutHi12 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi9) (Nat.mul_le_mul_left 14 cutHi12)))))
                              omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.mul_le_mul_left 40 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : c ≤ 1
                      · by_cases cutLo10 : vertices ≤ 52
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 53 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo9) (Nat.mul_le_mul_left 36 cutHi10)))))
                          omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : G ≤ 0
                        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi9 (Nat.mul_le_mul_left 4 cutLo10)))
                          omega
                        · have cutHi10 : 1 ≤ G := by omega
                          by_cases cutLo11 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 54 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi11)))))
                            omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.mul_le_mul_left 40 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ c := by omega
                  by_cases cutLo7 : c ≤ 1
                  · by_cases cutLo8 : vertices ≤ 50
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 51 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo7) (Nat.mul_le_mul_left 36 cutHi8)))))
                      omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi7 (Nat.mul_le_mul_left 4 cutLo8)))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 52 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi5) (Nat.mul_le_mul_left 4 cutHi9)))))
                        omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.mul_le_mul_left 40 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 36 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 49
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 50 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi3) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.mul_le_mul_left 40 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            by_cases cutLo4 : vertices ≤ 46
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 47 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 cutHi4)))))
              omega
        · have cutHi2 : 2 ≤ c := by omega
          by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi2 (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : vertices ≤ 47
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 48 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi1) (Nat.mul_le_mul_left 4 cutHi4)))))
              omega
  · by_cases cutLo0 : c ≤ 1
    · by_cases cutLo1 : c ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 10 pbig) (Nat.mul_le_mul_left 5 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ c := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi1 (Nat.mul_le_mul_left 4 cutLo2)))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : prod ≤ 39
          · by_cases cutLo4 : vertices ≤ 44
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.mul_le_mul_left 4 cutLo4))))
              omega
            · have cutHi4 : 45 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo0) (Nat.mul_le_mul_left 36 cutHi4)))))
              omega
          · have cutHi3 : 40 ≤ prod := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 5 cutLo0) (Nat.mul_le_mul_left 10 cutHi3)))))
            omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : prod ≤ 39
        · by_cases cutLo3 : vertices ≤ 45
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 4 cutLo3))))
            omega
          · have cutHi3 : 46 ≤ vertices := by omega
            by_cases cutLo4 : vertices ≤ 46
            · by_cases cutLo5 : c ≤ 2
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi3) (Nat.mul_le_mul_left 40 cutLo5)))))
                omega
              · have cutHi5 : 3 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo4) (Nat.mul_le_mul_left 5 cutHi5))))
                omega
            · have cutHi4 : 47 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hvc9) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 8 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 53 pbig) (Nat.mul_le_mul_left 24 cutHi4)))))
              omega
        · have cutHi2 : 40 ≤ prod := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : prod ≤ 40
      · by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : t₀ ≤ 195
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.mul_le_mul_left 20 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hp0) (Nat.mul_le_mul_left 36 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 34 cutLo2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 196 ≤ t₀ := by omega
            by_cases cutLo4 : n₀ ≤ 43
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 cutHi0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo1) (Nat.mul_le_mul_left 24 cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 44 ≤ n₀ := by omega
              by_cases cutLo5 : m₄ ≤ 14
              · by_cases cutLo6 : t₀ ≤ 196
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 32 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.he) (Nat.mul_le_mul_left 132 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.mul_le_mul_left 32 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 112 h.hI) (Nat.mul_le_mul_left 16 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hphys) (Nat.mul_le_mul_left 32 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 5 code) (Nat.mul_le_mul_left 32 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 130 hp0) (Nat.mul_le_mul_left 112 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 68 cutLo5) (Nat.mul_le_mul_left 100 cutLo6)))))
                  omega
                · have cutHi6 : 197 ≤ t₀ := by omega
                  by_cases cutLo7 : m₄ ≤ 13
                  · by_cases cutLo8 : n₄ ≤ 26
                    · have impossible := (Nat.add_le_add hqov (Nat.add_le_add cutLo7 (Nat.mul_le_mul_left 3 cutLo8)))
                      omega
                    · have cutHi8 : 27 ≤ n₄ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 32 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi0) (Nat.mul_le_mul_left 20 cutHi8)))))
                      omega
                  · have cutHi7 : 14 ≤ m₄ := by omega
                    by_cases cutLo8 : n₀ ≤ 44
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.mul_le_mul_left 60 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 48 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 20 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 48 cutHi0) (Nat.mul_le_mul_left 60 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 cutLo2) (Nat.mul_le_mul_left 20 cutLo5)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi6) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 45 ≤ n₀ := by omega
                      by_cases awayLo9 : prod ≤ 39
                      · have impossible := (Nat.add_le_add hp0 awayLo9)
                        omega
                      · by_cases awayHi9 : 41 ≤ prod
                        · have impossible := (Nat.add_le_add cutLo1 awayHi9)
                          omega
                        · have eqU7 : prod ≤ 40 := by omega
                          have eqL7 : 40 ≤ prod := by omega
                          by_cases awayLo10 : vertices ≤ 42
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hc1) (Nat.mul_le_mul_left 6 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 6 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve0) (Nat.mul_le_mul_left 3 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.mul_le_mul_left 12 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 11 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 6 hqb) (Nat.mul_le_mul_left 12 cutHi0))) (Nat.add_le_add (Nat.add_le_add cutHi6 (Nat.mul_le_mul_left 6 cutHi7)) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 12 awayLo10)))))
                            omega
                          · by_cases awayHi10 : 44 ≤ vertices
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 87 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi6) (Nat.mul_le_mul_left 46 awayHi10)))))
                              omega
                            · have eqU14 : vertices ≤ 43 := by omega
                              have eqL14 : 43 ≤ vertices := by omega
                              by_cases awayLo11 : c ≤ 1
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 3 hp0) (Nat.mul_le_mul_left 2 cutHi6))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 2 eqL14) (Nat.mul_le_mul_left 4 awayLo11)))))
                                omega
                              · by_cases awayHi11 : 3 ≤ c
                                · have impossible := (Nat.add_le_add cutLo2 awayHi11)
                                  omega
                                · have eqU0 : c ≤ 2 := by omega
                                  have eqL0 : 2 ≤ c := by omega
                                  exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
              · have cutHi5 : 15 ≤ m₄ := by omega
                by_cases awayLo6 : prod ≤ 39
                · have impossible := (Nat.add_le_add hp0 awayLo6)
                  omega
                · by_cases awayHi6 : 41 ≤ prod
                  · have impossible := (Nat.add_le_add cutLo1 awayHi6)
                    omega
                  · have eqU7 : prod ≤ 40 := by omega
                    have eqL7 : 40 ≤ prod := by omega
                    by_cases awayLo7 : vertices ≤ 42
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 7 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 5 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi0) (Nat.mul_le_mul_left 5 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.mul_le_mul_left 5 awayLo7)))))
                      omega
                    · by_cases awayHi7 : 44 ≤ vertices
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 awayHi7)))))
                        omega
                      · have eqU14 : vertices ≤ 43 := by omega
                        have eqL14 : 43 ≤ vertices := by omega
                        by_cases awayLo8 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 3 hp0) (Nat.mul_le_mul_left 2 cutHi3))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 2 eqL14) (Nat.mul_le_mul_left 4 awayLo8)))))
                          omega
                        · by_cases awayHi8 : 3 ≤ c
                          · have impossible := (Nat.add_le_add cutLo2 awayHi8)
                            omega
                          · have eqU0 : c ≤ 2 := by omega
                            have eqL0 : 2 ≤ c := by omega
                            exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
        · have cutHi2 : 3 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.mul_le_mul_left 3 cutHi2)))
          omega
      · have cutHi1 : 41 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hc1) (Nat.mul_le_mul_left 90 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.mul_le_mul_left 90 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hI) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 90 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.mul_le_mul_left 90 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 19 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 97 cutHi0) (Nat.mul_le_mul_left 119 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : prod ≤ 40
      · by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : t₀ ≤ 195
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.mul_le_mul_left 20 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hp0) (Nat.mul_le_mul_left 36 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 34 cutLo2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 196 ≤ t₀ := by omega
            by_cases cutLo4 : m₄ ≤ 12
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 4 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 32 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi0) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 13 ≤ m₄ := by omega
              by_cases cutLo5 : c ≤ 1
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 40 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi0) (Nat.mul_le_mul_left 24 cutLo5)))))
                omega
              · have cutHi5 : 2 ≤ c := by omega
                by_cases cutLo6 : t₀ ≤ 197
                · by_cases cutLo7 : n₀ ≤ 44
                  · by_cases cutLo8 : q₁ ≤ 36
                    · by_cases cutLo9 : m₄ ≤ 14
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 16 cutHi0)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo1) (Nat.mul_le_mul_left 16 cutHi5)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo7) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo8) (Nat.mul_le_mul_left 20 cutLo9)))))
                        omega
                      · have cutHi9 : 15 ≤ m₄ := by omega
                        by_cases awayLo10 : prod ≤ 39
                        · have impossible := (Nat.add_le_add hp0 awayLo10)
                          omega
                        · by_cases awayHi10 : 41 ≤ prod
                          · have impossible := (Nat.add_le_add cutLo1 awayHi10)
                            omega
                          · have eqU7 : prod ≤ 40 := by omega
                            have eqL7 : 40 ≤ prod := by omega
                            by_cases awayLo11 : vertices ≤ 42
                            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo1) (Nat.add_le_add cutHi5 awayLo11)))
                              omega
                            · by_cases awayHi11 : 44 ≤ vertices
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 awayHi11)))))
                                omega
                              · have eqU14 : vertices ≤ 43 := by omega
                                have eqL14 : 43 ≤ vertices := by omega
                                by_cases awayLo12 : c ≤ 1
                                · have impossible := (Nat.add_le_add cutHi5 awayLo12)
                                  omega
                                · by_cases awayHi12 : 3 ≤ c
                                  · have impossible := (Nat.add_le_add cutLo2 awayHi12)
                                    omega
                                  · have eqU0 : c ≤ 2 := by omega
                                    have eqL0 : 2 ≤ c := by omega
                                    exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                    · have cutHi8 : 37 ≤ q₁ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 16 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hp0) (Nat.mul_le_mul_left 16 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cutLo2) (Nat.mul_le_mul_left 20 cutHi8)))))
                      omega
                  · have cutHi7 : 45 ≤ n₀ := by omega
                    by_cases cutLo8 : m₄ ≤ 13
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 16 cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo6) (Nat.mul_le_mul_left 20 cutLo8)))))
                      omega
                    · have cutHi8 : 14 ≤ m₄ := by omega
                      by_cases awayLo9 : prod ≤ 39
                      · have impossible := (Nat.add_le_add hp0 awayLo9)
                        omega
                      · by_cases awayHi9 : 41 ≤ prod
                        · have impossible := (Nat.add_le_add cutLo1 awayHi9)
                          omega
                        · have eqU7 : prod ≤ 40 := by omega
                          have eqL7 : 40 ≤ prod := by omega
                          by_cases awayLo10 : vertices ≤ 42
                          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo1) (Nat.add_le_add cutHi5 awayLo10)))
                            omega
                          · by_cases awayHi10 : 44 ≤ vertices
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) (Nat.mul_le_mul_left 10 (Nat.zero_le d))))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 hp0) (Nat.mul_le_mul_left 30 cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi7) (Nat.mul_le_mul_left 46 awayHi10)))))
                              omega
                            · have eqU14 : vertices ≤ 43 := by omega
                              have eqL14 : 43 ≤ vertices := by omega
                              by_cases awayLo11 : c ≤ 1
                              · have impossible := (Nat.add_le_add cutHi5 awayLo11)
                                omega
                              · by_cases awayHi11 : 3 ≤ c
                                · have impossible := (Nat.add_le_add cutLo2 awayHi11)
                                  omega
                                · have eqU0 : c ≤ 2 := by omega
                                  have eqL0 : 2 ≤ c := by omega
                                  exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                · have cutHi6 : 198 ≤ t₀ := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.he) (Nat.mul_le_mul_left 3 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve1) (Nat.mul_le_mul_left 12 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h.hI) (Nat.mul_le_mul_left 9 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 12 hqb) (Nat.mul_le_mul_left 4 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 cutHi0) (Nat.mul_le_mul_left 3 cutLo2)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutHi4) (Nat.mul_le_mul_left 12 cutHi6)))))
                  omega
        · have cutHi2 : 3 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.mul_le_mul_left 3 cutHi2)))
          omega
      · have cutHi1 : 41 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hc1) (Nat.mul_le_mul_left 90 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.mul_le_mul_left 90 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hI) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 90 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.mul_le_mul_left 90 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 19 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 97 cutHi0) (Nat.mul_le_mul_left 119 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : d ≤ 0
          · by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.mul_le_mul_left 20 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hp0) (Nat.mul_le_mul_left 36 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 34 cutLo2) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : vertices ≤ 42
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 36 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo2) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 43 ≤ vertices := by omega
                by_cases cutLo6 : prod ≤ 40
                · by_cases cutLo7 : m₄ ≤ 14
                  · by_cases cutLo8 : m₄ ≤ 12
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 20 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 hp0) (Nat.mul_le_mul_left 20 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi5) (Nat.mul_le_mul_left 20 cutLo8)))))
                      omega
                    · have cutHi8 : 13 ≤ m₄ := by omega
                      by_cases cutLo9 : n₄ ≤ 26
                      · by_cases cutLo10 : t₀ ≤ 196
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add code (Nat.mul_le_mul_left 42 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo7) (Nat.mul_le_mul_left 20 cutLo10))))
                          omega
                        · have cutHi10 : 197 ≤ t₀ := by omega
                          by_cases cutLo11 : n₀ ≤ 44
                          · have impossible := (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo3) (Nat.mul_le_mul_left 16 cutHi5))) (Nat.add_le_add (Nat.mul_le_mul_left 18 cutLo6) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo7) (Nat.mul_le_mul_left 20 cutLo11))))
                            omega
                          · have cutHi11 : 45 ≤ n₀ := by omega
                            by_cases awayLo12 : prod ≤ 39
                            · have impossible := (Nat.add_le_add hp0 awayLo12)
                              omega
                            · by_cases awayHi12 : 41 ≤ prod
                              · have impossible := (Nat.add_le_add cutLo6 awayHi12)
                                omega
                              · have eqU7 : prod ≤ 40 := by omega
                                have eqL7 : 40 ≤ prod := by omega
                                by_cases awayLo13 : vertices ≤ 42
                                · have impossible := (Nat.add_le_add cutHi5 awayLo13)
                                  omega
                                · by_cases awayHi13 : 44 ≤ vertices
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 87 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi10) (Nat.mul_le_mul_left 46 awayHi13)))))
                                    omega
                                  · have eqU14 : vertices ≤ 43 := by omega
                                    have eqL14 : 43 ≤ vertices := by omega
                                    by_cases awayLo14 : c ≤ 1
                                    · have impossible := (Nat.add_le_add h.hc4 (Nat.add_le_add cutLo9 awayLo14))
                                      omega
                                    · by_cases awayHi14 : 3 ≤ c
                                      · have impossible := (Nat.add_le_add cutLo2 awayHi14)
                                        omega
                                      · have eqU0 : c ≤ 2 := by omega
                                        have eqL0 : 2 ≤ c := by omega
                                        exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                      · have cutHi9 : 27 ≤ n₄ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 32 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi5) (Nat.mul_le_mul_left 20 cutHi9)))))
                        omega
                  · have cutHi7 : 15 ≤ m₄ := by omega
                    by_cases awayLo8 : prod ≤ 39
                    · have impossible := (Nat.add_le_add hp0 awayLo8)
                      omega
                    · by_cases awayHi8 : 41 ≤ prod
                      · have impossible := (Nat.add_le_add cutLo6 awayHi8)
                        omega
                      · have eqU7 : prod ≤ 40 := by omega
                        have eqL7 : 40 ≤ prod := by omega
                        by_cases awayLo9 : vertices ≤ 42
                        · have impossible := (Nat.add_le_add cutHi5 awayLo9)
                          omega
                        · by_cases awayHi9 : 44 ≤ vertices
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 awayHi9)))))
                            omega
                          · have eqU14 : vertices ≤ 43 := by omega
                            have eqL14 : 43 ≤ vertices := by omega
                            by_cases awayLo10 : c ≤ 1
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 3 hp0) (Nat.mul_le_mul_left 2 cutHi4))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi7) (Nat.mul_le_mul_left 4 awayLo10)))))
                              omega
                            · by_cases awayHi10 : 3 ≤ c
                              · have impossible := (Nat.add_le_add cutLo2 awayHi10)
                                omega
                              · have eqU0 : c ≤ 2 := by omega
                                have eqL0 : 2 ≤ c := by omega
                                exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                · have cutHi6 : 41 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi5) (Nat.mul_le_mul_left 72 cutHi6)))))
                  omega
          · have cutHi3 : 1 ≤ d := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 16 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cutLo2) (Nat.mul_le_mul_left 20 cutHi3)))))
            omega
        · have cutHi2 : 3 ≤ c := by omega
          by_cases cutLo3 : prod ≤ 40
          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 41 ≤ prod := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 19 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi1) (Nat.mul_le_mul_left 65 cutHi3)))))
            omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 hqb) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : c ≤ 2
        · by_cases cutLo3 : d ≤ 0
          · by_cases cutLo4 : vertices ≤ 42
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 36 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo2) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 43 ≤ vertices := by omega
              by_cases cutLo5 : t₀ ≤ 195
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.mul_le_mul_left 20 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hp0) (Nat.mul_le_mul_left 36 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 34 cutLo2) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 196 ≤ t₀ := by omega
                by_cases cutLo6 : prod ≤ 40
                · by_cases cutLo7 : m₄ ≤ 14
                  · by_cases cutLo8 : m₄ ≤ 12
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 20 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 hp0) (Nat.mul_le_mul_left 20 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi4) (Nat.mul_le_mul_left 20 cutLo8)))))
                      omega
                    · have cutHi8 : 13 ≤ m₄ := by omega
                      by_cases cutLo9 : n₄ ≤ 26
                      · by_cases cutLo10 : t₀ ≤ 196
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add code (Nat.mul_le_mul_left 42 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo7) (Nat.mul_le_mul_left 20 cutLo10))))
                          omega
                        · have cutHi10 : 197 ≤ t₀ := by omega
                          by_cases cutLo11 : n₀ ≤ 44
                          · have impossible := (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo3) (Nat.mul_le_mul_left 16 cutHi4))) (Nat.add_le_add (Nat.mul_le_mul_left 18 cutLo6) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo7) (Nat.mul_le_mul_left 20 cutLo11))))
                            omega
                          · have cutHi11 : 45 ≤ n₀ := by omega
                            by_cases awayLo12 : prod ≤ 39
                            · have impossible := (Nat.add_le_add hp0 awayLo12)
                              omega
                            · by_cases awayHi12 : 41 ≤ prod
                              · have impossible := (Nat.add_le_add cutLo6 awayHi12)
                                omega
                              · have eqU7 : prod ≤ 40 := by omega
                                have eqL7 : 40 ≤ prod := by omega
                                by_cases awayLo13 : vertices ≤ 42
                                · have impossible := (Nat.add_le_add cutHi4 awayLo13)
                                  omega
                                · by_cases awayHi13 : 44 ≤ vertices
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 87 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi10) (Nat.mul_le_mul_left 46 awayHi13)))))
                                    omega
                                  · have eqU14 : vertices ≤ 43 := by omega
                                    have eqL14 : 43 ≤ vertices := by omega
                                    by_cases awayLo14 : c ≤ 1
                                    · have impossible := (Nat.add_le_add h.hc4 (Nat.add_le_add cutLo9 awayLo14))
                                      omega
                                    · by_cases awayHi14 : 3 ≤ c
                                      · have impossible := (Nat.add_le_add cutLo2 awayHi14)
                                        omega
                                      · have eqU0 : c ≤ 2 := by omega
                                        have eqL0 : 2 ≤ c := by omega
                                        exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                      · have cutHi9 : 27 ≤ n₄ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 32 hp0))) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi4) (Nat.mul_le_mul_left 20 cutHi9)))))
                        omega
                  · have cutHi7 : 15 ≤ m₄ := by omega
                    by_cases awayLo8 : prod ≤ 39
                    · have impossible := (Nat.add_le_add hp0 awayLo8)
                      omega
                    · by_cases awayHi8 : 41 ≤ prod
                      · have impossible := (Nat.add_le_add cutLo6 awayHi8)
                        omega
                      · have eqU7 : prod ≤ 40 := by omega
                        have eqL7 : 40 ≤ prod := by omega
                        by_cases awayLo9 : vertices ≤ 42
                        · have impossible := (Nat.add_le_add cutHi4 awayLo9)
                          omega
                        · by_cases awayHi9 : 44 ≤ vertices
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.mul_le_mul_left 36 awayHi9)))))
                            omega
                          · have eqU14 : vertices ≤ 43 := by omega
                            have eqL14 : 43 ≤ vertices := by omega
                            by_cases awayLo10 : c ≤ 1
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 3 hp0) (Nat.mul_le_mul_left 2 cutHi4))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi7) (Nat.mul_le_mul_left 4 awayLo10)))))
                              omega
                            · by_cases awayHi10 : 3 ≤ c
                              · have impossible := (Nat.add_le_add cutLo2 awayHi10)
                                omega
                              · have eqU0 : c ≤ 2 := by omega
                                have eqL0 : 2 ≤ c := by omega
                                exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                · have cutHi6 : 41 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi4) (Nat.mul_le_mul_left 72 cutHi6)))))
                  omega
          · have cutHi3 : 1 ≤ d := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 16 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cutLo2) (Nat.mul_le_mul_left 20 cutHi3)))))
            omega
        · have cutHi2 : 3 ≤ c := by omega
          by_cases cutLo3 : prod ≤ 40
          · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi2) (Nat.mul_le_mul_left 4 cutLo3)))
            omega
          · have cutHi3 : 41 ≤ prod := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 19 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi1) (Nat.mul_le_mul_left 65 cutHi3)))))
            omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 hqb) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · by_cases cutLo3 : vertices ≤ 42
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 36 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 43 ≤ vertices := by omega
            by_cases cutLo4 : n₀ ≤ 48
            · by_cases cutLo5 : q₁ ≤ 35
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 36 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hp1) (Nat.mul_le_mul_left 30 large)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutHi5)))))
                omega
            · have cutHi4 : 49 ≤ n₀ := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.mul_le_mul_left 5 large)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 2 cutHi4)))))
              omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : prod ≤ 39
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 cutLo3))))
            omega
          · have cutHi3 : 40 ≤ prod := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hc1) (Nat.mul_le_mul_left 108 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 156 h.he) (Nat.mul_le_mul_left 296 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hreserve1) (Nat.mul_le_mul_left 156 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 498 h.hI) (Nat.mul_le_mul_left 78 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 342 h.hphys) (Nat.mul_le_mul_left 156 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 7 code) (Nat.mul_le_mul_left 156 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hqov) (Nat.mul_le_mul_left 230 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 498 cutHi2) (Nat.mul_le_mul_left 140 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : prod ≤ 40
              · by_cases cutLo6 : m₄ ≤ 12
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 4 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 cutHi3) (Nat.mul_le_mul_left 20 cutLo6)))))
                  omega
                · have cutHi6 : 13 ≤ m₄ := by omega
                  by_cases cutLo7 : c ≤ 1
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi3) (Nat.mul_le_mul_left 24 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : t₀ ≤ 197
                    · by_cases cutLo9 : n₀ ≤ 44
                      · by_cases cutLo10 : q₁ ≤ 36
                        · by_cases cutLo11 : m₄ ≤ 14
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 16 cutHi2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 cutLo5) (Nat.mul_le_mul_left 16 cutHi7)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo9) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo10) (Nat.mul_le_mul_left 20 cutLo11)))))
                            omega
                          · have cutHi11 : 15 ≤ m₄ := by omega
                            by_cases awayLo12 : prod ≤ 39
                            · have impossible := (Nat.add_le_add cutHi3 awayLo12)
                              omega
                            · by_cases awayHi12 : 41 ≤ prod
                              · have impossible := (Nat.add_le_add cutLo5 awayHi12)
                                omega
                              · have eqU7 : prod ≤ 40 := by omega
                                have eqL7 : 40 ≤ prod := by omega
                                by_cases awayLo13 : vertices ≤ 42
                                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo5) (Nat.add_le_add cutHi7 awayLo13)))
                                  omega
                                · by_cases awayHi13 : 44 ≤ vertices
                                  · have impossible := (Nat.add_le_add cutLo1 awayHi13)
                                    omega
                                  · have eqU14 : vertices ≤ 43 := by omega
                                    have eqL14 : 43 ≤ vertices := by omega
                                    by_cases awayLo14 : c ≤ 1
                                    · have impossible := (Nat.add_le_add cutHi7 awayLo14)
                                      omega
                                    · by_cases awayHi14 : 3 ≤ c
                                      · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 3 awayHi14)))
                                        omega
                                      · have eqU0 : c ≤ 2 := by omega
                                        have eqL0 : 2 ≤ c := by omega
                                        exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                        · have cutHi10 : 37 ≤ q₁ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc4) (Nat.mul_le_mul_left 26 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap390) (Nat.mul_le_mul_left 34 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 h.hphys) code) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqb) (Nat.mul_le_mul_left 6 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 cutLo1) (Nat.mul_le_mul_left 34 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi4) (Nat.mul_le_mul_left 26 cutHi10)))))
                          omega
                      · have cutHi9 : 45 ≤ n₀ := by omega
                        by_cases cutLo10 : n₁ ≤ 29
                        · by_cases cutLo11 : m₄ ≤ 13
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo8) (Nat.mul_le_mul_left 20 cutLo11)))))
                            omega
                          · have cutHi11 : 14 ≤ m₄ := by omega
                            by_cases awayLo12 : prod ≤ 39
                            · have impossible := (Nat.add_le_add cutHi3 awayLo12)
                              omega
                            · by_cases awayHi12 : 41 ≤ prod
                              · have impossible := (Nat.add_le_add cutLo5 awayHi12)
                                omega
                              · have eqU7 : prod ≤ 40 := by omega
                                have eqL7 : 40 ≤ prod := by omega
                                by_cases awayLo13 : vertices ≤ 42
                                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo5) (Nat.add_le_add cutHi7 awayLo13)))
                                  omega
                                · by_cases awayHi13 : 44 ≤ vertices
                                  · have impossible := (Nat.add_le_add cutLo1 awayHi13)
                                    omega
                                  · have eqU14 : vertices ≤ 43 := by omega
                                    have eqL14 : 43 ≤ vertices := by omega
                                    by_cases awayLo14 : c ≤ 1
                                    · have impossible := (Nat.add_le_add cutHi7 awayLo14)
                                      omega
                                    · by_cases awayHi14 : 3 ≤ c
                                      · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 3 awayHi14)))
                                        omega
                                      · have eqU0 : c ≤ 2 := by omega
                                        have eqL0 : 2 ≤ c := by omega
                                        exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                        · have cutHi10 : 30 ≤ n₁ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hr9)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 40 (Nat.zero_le d))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 16 cutHi2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 85 cutHi3) (Nat.mul_le_mul_left 16 cutHi7)) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi9) (Nat.mul_le_mul_left 30 cutHi10)))))
                          omega
                    · have cutHi8 : 198 ≤ t₀ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 3 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 6 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqov) (Nat.mul_le_mul_left 6 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutHi6) (Nat.mul_le_mul_left 6 cutHi8)))))
                      omega
              · have cutHi5 : 41 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 19 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi2) (Nat.mul_le_mul_left 65 cutHi5)))))
                omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : d ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 13 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hf9) (Nat.mul_le_mul_left 7 h.hv9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 cutHi1) (Nat.mul_le_mul_left 22 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ d := by omega
              by_cases cutLo5 : q₁ ≤ 36
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 37 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 40 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 60 cutHi5)))))
                omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 hqb) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · by_cases cutLo3 : vertices ≤ 42
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 36 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 43 ≤ vertices := by omega
            by_cases cutLo4 : n₀ ≤ 48
            · by_cases cutLo5 : q₁ ≤ 35
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 36 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hp1) (Nat.mul_le_mul_left 30 large)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutHi5)))))
                omega
            · have cutHi4 : 49 ≤ n₀ := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.mul_le_mul_left 5 large)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 2 cutHi4)))))
              omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : prod ≤ 39
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 cutLo3))))
            omega
          · have cutHi3 : 40 ≤ prod := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hc1) (Nat.mul_le_mul_left 108 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 156 h.he) (Nat.mul_le_mul_left 296 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hreserve1) (Nat.mul_le_mul_left 156 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 498 h.hI) (Nat.mul_le_mul_left 78 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 342 h.hphys) (Nat.mul_le_mul_left 156 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 7 code) (Nat.mul_le_mul_left 156 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hqov) (Nat.mul_le_mul_left 230 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 498 cutHi2) (Nat.mul_le_mul_left 140 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : m₄ ≤ 12
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 4 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 cutHi3) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 13 ≤ m₄ := by omega
                by_cases cutLo6 : prod ≤ 40
                · by_cases cutLo7 : n₀ ≤ 43
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hphys) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 24 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 20 cutHi4)) (Nat.add_le_add (Nat.mul_le_mul_left 68 cutLo6) (Nat.mul_le_mul_left 20 cutLo7)))))
                    omega
                  · have cutHi7 : 44 ≤ n₀ := by omega
                    by_cases cutLo8 : c ≤ 1
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi3) (Nat.mul_le_mul_left 24 cutLo8)))))
                      omega
                    · have cutHi8 : 2 ≤ c := by omega
                      by_cases cutLo9 : m₄ ≤ 14
                      · by_cases cutLo10 : t₀ ≤ 196
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo9) (Nat.mul_le_mul_left 20 cutLo10)))))
                          omega
                        · have cutHi10 : 197 ≤ t₀ := by omega
                          by_cases cutLo11 : n₀ ≤ 44
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.mul_le_mul_left 60 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 60 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hphys) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 20 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 12 cutLo1) (Nat.mul_le_mul_left 60 cutHi2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 cutLo6) (Nat.mul_le_mul_left 20 cutLo9)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi10) (Nat.mul_le_mul_left 60 cutLo11)))))
                            omega
                          · have cutHi11 : 45 ≤ n₀ := by omega
                            by_cases cutLo12 : m₄ ≤ 13
                            · by_cases cutLo13 : t₀ ≤ 197
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo12) (Nat.mul_le_mul_left 20 cutLo13)))))
                                omega
                              · have cutHi13 : 198 ≤ t₀ := by omega
                                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 3 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 6 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqov) (Nat.mul_le_mul_left 6 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo6) (Nat.mul_le_mul_left 6 cutHi13)))))
                                omega
                            · have cutHi12 : 14 ≤ m₄ := by omega
                              by_cases awayLo13 : prod ≤ 39
                              · have impossible := (Nat.add_le_add cutHi3 awayLo13)
                                omega
                              · by_cases awayHi13 : 41 ≤ prod
                                · have impossible := (Nat.add_le_add cutLo6 awayHi13)
                                  omega
                                · have eqU7 : prod ≤ 40 := by omega
                                  have eqL7 : 40 ≤ prod := by omega
                                  by_cases awayLo14 : vertices ≤ 42
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo6) (Nat.add_le_add cutHi8 awayLo14)))
                                    omega
                                  · by_cases awayHi14 : 44 ≤ vertices
                                    · have impossible := (Nat.add_le_add cutLo1 awayHi14)
                                      omega
                                    · have eqU14 : vertices ≤ 43 := by omega
                                      have eqL14 : 43 ≤ vertices := by omega
                                      by_cases awayLo15 : c ≤ 1
                                      · have impossible := (Nat.add_le_add cutHi8 awayLo15)
                                        omega
                                      · by_cases awayHi15 : 3 ≤ c
                                        · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo6) (Nat.mul_le_mul_left 3 awayHi15)))
                                          omega
                                        · have eqU0 : c ≤ 2 := by omega
                                          have eqL0 : 2 ≤ c := by omega
                                          exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                      · have cutHi9 : 15 ≤ m₄ := by omega
                        by_cases awayLo10 : prod ≤ 39
                        · have impossible := (Nat.add_le_add cutHi3 awayLo10)
                          omega
                        · by_cases awayHi10 : 41 ≤ prod
                          · have impossible := (Nat.add_le_add cutLo6 awayHi10)
                            omega
                          · have eqU7 : prod ≤ 40 := by omega
                            have eqL7 : 40 ≤ prod := by omega
                            by_cases awayLo11 : vertices ≤ 42
                            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo6) (Nat.add_le_add cutHi8 awayLo11)))
                              omega
                            · by_cases awayHi11 : 44 ≤ vertices
                              · have impossible := (Nat.add_le_add cutLo1 awayHi11)
                                omega
                              · have eqU14 : vertices ≤ 43 := by omega
                                have eqL14 : 43 ≤ vertices := by omega
                                by_cases awayLo12 : c ≤ 1
                                · have impossible := (Nat.add_le_add cutHi8 awayLo12)
                                  omega
                                · by_cases awayHi12 : 3 ≤ c
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo6) (Nat.mul_le_mul_left 3 awayHi12)))
                                    omega
                                  · have eqU0 : c ≤ 2 := by omega
                                    have eqL0 : 2 ≤ c := by omega
                                    exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                · have cutHi6 : 41 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 19 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi2) (Nat.mul_le_mul_left 65 cutHi6)))))
                  omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : d ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 13 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hf9) (Nat.mul_le_mul_left 7 h.hv9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 cutHi1) (Nat.mul_le_mul_left 22 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ d := by omega
              by_cases cutLo5 : q₁ ≤ 36
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 37 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 40 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 60 cutHi5)))))
                omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 hqb) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · by_cases cutLo3 : vertices ≤ 42
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 36 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 43 ≤ vertices := by omega
            by_cases cutLo4 : n₀ ≤ 48
            · by_cases cutLo5 : q₁ ≤ 35
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 36 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hp1) (Nat.mul_le_mul_left 30 large)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutHi5)))))
                omega
            · have cutHi4 : 49 ≤ n₀ := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.mul_le_mul_left 5 large)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 2 cutHi4)))))
              omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : prod ≤ 39
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 cutLo3))))
            omega
          · have cutHi3 : 40 ≤ prod := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hc1) (Nat.mul_le_mul_left 108 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 156 h.he) (Nat.mul_le_mul_left 296 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hreserve1) (Nat.mul_le_mul_left 156 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 498 h.hI) (Nat.mul_le_mul_left 78 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 342 h.hphys) (Nat.mul_le_mul_left 156 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 7 code) (Nat.mul_le_mul_left 156 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hqov) (Nat.mul_le_mul_left 230 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 498 cutHi2) (Nat.mul_le_mul_left 140 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : prod ≤ 40
              · by_cases cutLo6 : m₄ ≤ 12
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 4 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 cutHi3) (Nat.mul_le_mul_left 20 cutLo6)))))
                  omega
                · have cutHi6 : 13 ≤ m₄ := by omega
                  by_cases cutLo7 : c ≤ 1
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi3) (Nat.mul_le_mul_left 24 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : t₀ ≤ 197
                    · by_cases cutLo9 : n₁ ≤ 29
                      · by_cases cutLo10 : n₀ ≤ 43
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hphys) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 24 cutLo1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 20 cutHi4)) (Nat.add_le_add (Nat.mul_le_mul_left 68 cutLo5) (Nat.mul_le_mul_left 20 cutLo10)))))
                          omega
                        · have cutHi10 : 44 ≤ n₀ := by omega
                          by_cases cutLo11 : m₄ ≤ 14
                          · by_cases cutLo12 : t₀ ≤ 196
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo11) (Nat.mul_le_mul_left 20 cutLo12)))))
                              omega
                            · have cutHi12 : 197 ≤ t₀ := by omega
                              by_cases cutLo13 : m₄ ≤ 13
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo8) (Nat.mul_le_mul_left 20 cutLo13)))))
                                omega
                              · have cutHi13 : 14 ≤ m₄ := by omega
                                by_cases cutLo14 : n₀ ≤ 44
                                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.mul_le_mul_left 60 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 60 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hphys) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 20 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 12 cutLo1) (Nat.mul_le_mul_left 60 cutHi2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 cutLo5) (Nat.mul_le_mul_left 20 cutLo11)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi12) (Nat.mul_le_mul_left 60 cutLo14)))))
                                  omega
                                · have cutHi14 : 45 ≤ n₀ := by omega
                                  by_cases awayLo15 : prod ≤ 39
                                  · have impossible := (Nat.add_le_add cutHi3 awayLo15)
                                    omega
                                  · by_cases awayHi15 : 41 ≤ prod
                                    · have impossible := (Nat.add_le_add cutLo5 awayHi15)
                                      omega
                                    · have eqU7 : prod ≤ 40 := by omega
                                      have eqL7 : 40 ≤ prod := by omega
                                      by_cases awayLo16 : vertices ≤ 42
                                      · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo5) (Nat.add_le_add cutHi7 awayLo16)))
                                        omega
                                      · by_cases awayHi16 : 44 ≤ vertices
                                        · have impossible := (Nat.add_le_add cutLo1 awayHi16)
                                          omega
                                        · have eqU14 : vertices ≤ 43 := by omega
                                          have eqL14 : 43 ≤ vertices := by omega
                                          by_cases awayLo17 : c ≤ 1
                                          · have impossible := (Nat.add_le_add cutHi7 awayLo17)
                                            omega
                                          · by_cases awayHi17 : 3 ≤ c
                                            · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 3 awayHi17)))
                                              omega
                                            · have eqU0 : c ≤ 2 := by omega
                                              have eqL0 : 2 ≤ c := by omega
                                              exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                          · have cutHi11 : 15 ≤ m₄ := by omega
                            by_cases awayLo12 : prod ≤ 39
                            · have impossible := (Nat.add_le_add cutHi3 awayLo12)
                              omega
                            · by_cases awayHi12 : 41 ≤ prod
                              · have impossible := (Nat.add_le_add cutLo5 awayHi12)
                                omega
                              · have eqU7 : prod ≤ 40 := by omega
                                have eqL7 : 40 ≤ prod := by omega
                                by_cases awayLo13 : vertices ≤ 42
                                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hI (Nat.add_le_add h.hphys cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo5) (Nat.add_le_add cutHi7 awayLo13)))
                                  omega
                                · by_cases awayHi13 : 44 ≤ vertices
                                  · have impossible := (Nat.add_le_add cutLo1 awayHi13)
                                    omega
                                  · have eqU14 : vertices ≤ 43 := by omega
                                    have eqL14 : 43 ≤ vertices := by omega
                                    by_cases awayLo14 : c ≤ 1
                                    · have impossible := (Nat.add_le_add cutHi7 awayLo14)
                                      omega
                                    · by_cases awayHi14 : 3 ≤ c
                                      · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 3 awayHi14)))
                                        omega
                                      · have eqU0 : c ≤ 2 := by omega
                                        have eqL0 : 2 ≤ c := by omega
                                        exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                      · have cutHi9 : 30 ≤ n₁ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo1) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 cutHi3) (Nat.mul_le_mul_left 20 cutHi9)))))
                        omega
                    · have cutHi8 : 198 ≤ t₀ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 3 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 6 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqov) (Nat.mul_le_mul_left 6 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutHi6) (Nat.mul_le_mul_left 6 cutHi8)))))
                      omega
              · have cutHi5 : 41 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 19 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi2) (Nat.mul_le_mul_left 65 cutHi5)))))
                omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : d ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 13 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hf9) (Nat.mul_le_mul_left 7 h.hv9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 cutHi1) (Nat.mul_le_mul_left 22 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ d := by omega
              by_cases cutLo5 : q₁ ≤ 36
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi4) (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 37 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 40 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 60 cutHi5)))))
                omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 hqb) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 3
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · by_cases cutLo3 : vertices ≤ 42
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 36 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 43 ≤ vertices := by omega
            by_cases cutLo4 : n₀ ≤ 48
            · by_cases cutLo5 : q₁ ≤ 35
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo5)))
                omega
              · have cutHi5 : 36 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hp1) (Nat.mul_le_mul_left 30 large)) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutLo2) (Nat.mul_le_mul_left 20 cutHi5)))))
                omega
            · have cutHi4 : 49 ≤ n₀ := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.mul_le_mul_left 5 large)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 2 cutHi4)))))
              omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : prod ≤ 39
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutLo1 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi2) (Nat.mul_le_mul_left 2 cutLo3))))
            omega
          · have cutHi3 : 40 ≤ prod := by omega
            by_cases cutLo4 : t₀ ≤ 195
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hc1) (Nat.mul_le_mul_left 108 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 156 h.he) (Nat.mul_le_mul_left 296 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hreserve1) (Nat.mul_le_mul_left 156 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 498 h.hI) (Nat.mul_le_mul_left 78 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 342 h.hphys) (Nat.mul_le_mul_left 156 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 7 code) (Nat.mul_le_mul_left 156 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hqov) (Nat.mul_le_mul_left 230 cutLo1)) (Nat.add_le_add (Nat.mul_le_mul_left 498 cutHi2) (Nat.mul_le_mul_left 140 cutLo4)))))
              omega
            · have cutHi4 : 196 ≤ t₀ := by omega
              by_cases cutLo5 : m₄ ≤ 12
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.mul_le_mul_left 4 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 20 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 32 cutHi3) (Nat.mul_le_mul_left 20 cutLo5)))))
                omega
              · have cutHi5 : 13 ≤ m₄ := by omega
                by_cases cutLo6 : c ≤ 1
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi3) (Nat.mul_le_mul_left 24 cutLo6)))))
                  omega
                · have cutHi6 : 2 ≤ c := by omega
                  by_cases cutLo7 : vertices ≤ 42
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hc1) (Nat.mul_le_mul_left 108 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 156 h.he) (Nat.mul_le_mul_left 140 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hreserve0) (Nat.mul_le_mul_left 78 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 156 cap390) (Nat.mul_le_mul_left 288 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hl9) (Nat.mul_le_mul_left 272 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 156 (Nat.zero_le d)) (Nat.mul_le_mul_left 7 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 156 hqb) (Nat.mul_le_mul_left 16 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 288 cutHi2) (Nat.mul_le_mul_left 160 cutLo7)))))
                    omega
                  · have cutHi7 : 43 ≤ vertices := by omega
                    by_cases cutLo8 : t₀ ≤ 197
                    · by_cases cutLo9 : n₀ ≤ 44
                      · by_cases cutLo10 : prod ≤ 40
                        · by_cases cutLo11 : q₁ ≤ 36
                          · by_cases cutLo12 : m₄ ≤ 14
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add code (Nat.mul_le_mul_left 16 cutHi7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo9) (Nat.mul_le_mul_left 8 cutLo10)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo11) (Nat.mul_le_mul_left 20 cutLo12))))
                              omega
                            · have cutHi12 : 15 ≤ m₄ := by omega
                              by_cases awayLo13 : prod ≤ 39
                              · have impossible := (Nat.add_le_add cutHi3 awayLo13)
                                omega
                              · by_cases awayHi13 : 41 ≤ prod
                                · have impossible := (Nat.add_le_add cutLo10 awayHi13)
                                  omega
                                · have eqU7 : prod ≤ 40 := by omega
                                  have eqL7 : 40 ≤ prod := by omega
                                  by_cases awayLo14 : vertices ≤ 42
                                  · have impossible := (Nat.add_le_add cutHi7 awayLo14)
                                    omega
                                  · by_cases awayHi14 : 44 ≤ vertices
                                    · have impossible := (Nat.add_le_add cutLo1 awayHi14)
                                      omega
                                    · have eqU14 : vertices ≤ 43 := by omega
                                      have eqL14 : 43 ≤ vertices := by omega
                                      by_cases awayLo15 : c ≤ 1
                                      · have impossible := (Nat.add_le_add cutHi6 awayLo15)
                                        omega
                                      · by_cases awayHi15 : 3 ≤ c
                                        · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo10) (Nat.mul_le_mul_left 3 awayHi15)))
                                          omega
                                        · have eqU0 : c ≤ 2 := by omega
                                          have eqL0 : 2 ≤ c := by omega
                                          exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                          · have cutHi11 : 37 ≤ q₁ := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc4) (Nat.mul_le_mul_left 26 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap390) (Nat.mul_le_mul_left 34 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 h.hphys) code) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqb) (Nat.mul_le_mul_left 6 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 cutLo1) (Nat.mul_le_mul_left 34 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi4) (Nat.mul_le_mul_left 26 cutHi11)))))
                            omega
                        · have cutHi10 : 41 ≤ prod := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 10 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hl9) (Nat.mul_le_mul_left 20 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 (Nat.zero_le d)) code) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 cutLo0) (Nat.mul_le_mul_left 10 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi7) (Nat.mul_le_mul_left 97 cutHi10)))))
                          omega
                      · have cutHi9 : 45 ≤ n₀ := by omega
                        by_cases cutLo10 : m₄ ≤ 13
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add code (Nat.mul_le_mul_left 42 cutHi3))) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo8) (Nat.mul_le_mul_left 20 cutLo10))))
                          omega
                        · have cutHi10 : 14 ≤ m₄ := by omega
                          by_cases awayLo11 : prod ≤ 39
                          · have impossible := (Nat.add_le_add cutHi3 awayLo11)
                            omega
                          · by_cases awayHi11 : 41 ≤ prod
                            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve0 (Nat.zero_le d)) (Nat.add_le_add cutLo8 (Nat.add_le_add cutHi9 (Nat.mul_le_mul_left 3 awayHi11))))
                              omega
                            · have eqU7 : prod ≤ 40 := by omega
                              have eqL7 : 40 ≤ prod := by omega
                              by_cases awayLo12 : vertices ≤ 42
                              · have impossible := (Nat.add_le_add cutHi7 awayLo12)
                                omega
                              · by_cases awayHi12 : 44 ≤ vertices
                                · have impossible := (Nat.add_le_add cutLo1 awayHi12)
                                  omega
                                · have eqU14 : vertices ≤ 43 := by omega
                                  have eqL14 : 43 ≤ vertices := by omega
                                  by_cases awayLo13 : c ≤ 1
                                  · have impossible := (Nat.add_le_add cutHi6 awayLo13)
                                    omega
                                  · by_cases awayHi13 : 3 ≤ c
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 4 eqU7) (Nat.mul_le_mul_left 3 awayHi13)))
                                      omega
                                    · have eqU0 : c ≤ 2 := by omega
                                      have eqL0 : 2 ≤ c := by omega
                                      exact forbidden (Or.inr ⟨by omega, by omega, by omega⟩)
                    · have cutHi8 : 198 ≤ t₀ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 42 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 84 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 84 h.hI) (Nat.mul_le_mul_left 84 h.hf9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 84 hqb) (Nat.mul_le_mul_left 28 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 cutHi2) (Nat.mul_le_mul_left 36 cutHi5)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi7) (Nat.mul_le_mul_left 64 cutHi8)))))
                      omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : q₁ ≤ 35
          · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo3)))
            omega
          · have cutHi3 : 36 ≤ q₁ := by omega
            by_cases cutLo4 : n₀ ≤ 45
            · by_cases cutLo5 : c ≤ 1
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 8 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.mul_le_mul_left 28 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo4) (Nat.mul_le_mul_left 26 cutLo5)))))
                omega
              · have cutHi5 : 2 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hv9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 18 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 18 cutHi2) (Nat.mul_le_mul_left 14 cutHi5)))))
                omega
            · have cutHi4 : 46 ≤ n₀ := by omega
              by_cases cutLo5 : prod ≤ 39
              · by_cases cutLo6 : t₀ ≤ 196
                · by_cases cutLo7 : t₀ ≤ 195
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 60 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 20 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 166 large) (Nat.mul_le_mul_left 48 cutHi1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 cutHi2) (Nat.mul_le_mul_left 60 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutHi4) (Nat.mul_le_mul_left 60 cutLo7)))))
                    omega
                  · have cutHi7 : 196 ≤ t₀ := by omega
                    by_cases cutLo8 : n₀ ≤ 46
                    · by_cases cutLo9 : m₄ ≤ 13
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add code (Nat.mul_le_mul_left 42 large))) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo6) (Nat.mul_le_mul_left 20 cutLo9))))
                        omega
                      · have cutHi9 : 14 ≤ m₄ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 3 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hv9) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 outside) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi1) (Nat.mul_le_mul_left 4 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi7) (Nat.mul_le_mul_left 6 cutHi9)))))
                        omega
                    · have cutHi8 : 47 ≤ n₀ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 60 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 20 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 166 large) (Nat.mul_le_mul_left 48 cutHi1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 cutHi2) (Nat.mul_le_mul_left 60 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo6) (Nat.mul_le_mul_left 60 cutHi8)))))
                      omega
                · have cutHi6 : 197 ≤ t₀ := by omega
                  by_cases cutLo7 : d ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 13 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hf9) (Nat.mul_le_mul_left 7 h.hv9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 cutHi1) (Nat.mul_le_mul_left 22 cutHi2)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 20 cutLo7)))))
                    omega
                  · have cutHi7 : 1 ≤ d := by omega
                    by_cases cutLo8 : m₄ ≤ 12
                    · by_cases cutLo9 : d ≤ 1
                      · by_cases cutLo10 : q₁ ≤ 36
                        · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi7) (Nat.mul_le_mul_left 2 cutLo10)))
                          omega
                        · have cutHi10 : 37 ≤ q₁ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 40 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 48 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi2) (Nat.mul_le_mul_left 60 cutHi10)))))
                          omega
                      · have cutHi9 : 2 ≤ d := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 6 h.hr9))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 2 outside) large)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi6) (Nat.mul_le_mul_left 6 cutHi9)))))
                        omega
                    · have cutHi8 : 13 ≤ m₄ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 3 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hv9) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 outside) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi1) (Nat.mul_le_mul_left 4 cutHi2))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi6) (Nat.mul_le_mul_left 6 cutHi8)))))
                      omega
              · have cutHi5 : 40 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 30 h.hv9)) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 46 cutHi1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi2) (Nat.mul_le_mul_left 10 cutHi3)) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutHi4) (Nat.mul_le_mul_left 72 cutHi5)))))
                omega
    · have cutHi0 : 4 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 hqb) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : prod ≤ 40
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 108 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hphys) (Nat.mul_le_mul_left 3 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqa) (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutLo0) (Nat.mul_le_mul_left 112 cutHi1)))))
        omega
    · have cutHi0 : 41 ≤ prod := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 outside) (Nat.mul_le_mul_left 200 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
private theorem shallow451 (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 451) :
    Floor449Tiers.shallow p ≤ 390 := by
  obtain ⟨hlen,_,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨_,out,nd⟩ := noDup_outputs_of_valid col
  have t16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have t25 := RankLossResult.rank_loss_reads p hv 25
  have e0 := countGt_ge_sub 0 p.outputs out nd
  have e1 := countGt_ge_sub 1 p.outputs out nd
  have total := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) out
  unfold Floor449Tiers.shallow exitReadsAbove at *
  omega

theorem cost_ge_452 (p : Program) (hv : ValidMatmul4x4 p) : 452 ≤ p.cost := by
  by_cases h : p.cost ≤ 451
  · obtain ⟨freq,nd,degree,clean,counts⟩ := Floor449Census.program_counts p hv
    have hlimit := shallow451 p hv h
    obtain ⟨code,codeSmall⟩ := ComponentSupply.program_code_budget p hv
    obtain ⟨comp,compSmall⟩ := ComponentSupply.program_budget p hv
    exfalso
    exact impossible counts hlimit (by omega) (fun hs => by have b := codeSmall hs; omega)
      (by omega) (fun hs => by have b := compSmall hs; omega)
      (ComponentLeafExclusion.forbidden p hv freq nd degree)
  · omega

#print axioms cost_ge_452
end Matmul4x4.Proofs.Component451
