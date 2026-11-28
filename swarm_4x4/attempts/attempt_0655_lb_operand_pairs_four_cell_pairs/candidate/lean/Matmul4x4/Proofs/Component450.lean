import Matmul4x4.Proofs.Floor449Census
import Matmul4x4.Proofs.ComponentSupply
namespace Matmul4x4.Proofs.Component450
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse Cap448FamilyProgram
set_option maxHeartbeats 30000000 in
private theorem impossible {limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix : Nat}
    (h : Floor449Census.Counts limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix)
    (hlimit : limit ≤ 389)
    (code : 16*vertices + 1200 ≤ 20*n₀ + 20*m₄ + 18*prod + 20*d)
    (codeSmall : prod ≤ 38 → 16*vertices + 1205 ≤ 20*n₀ + 20*m₄ + 18*prod + 20*d) : False := by
  have cap389 := Nat.le_trans h.hcap hlimit
  have qsplit : (q₄≤0 ∧ 0≤q₄ ∧ 96≤3*n₄+m₄ ∧ 43≤n₄+m₄) ∨
      (q₄≤1 ∧ 1≤q₄ ∧ 95≤3*n₄+m₄ ∧ 42≤n₄+m₄) ∨
      (q₄≤2 ∧ 2≤q₄ ∧ 92≤3*n₄+m₄ ∧ 39≤n₄+m₄) ∨ 3≤q₄ := by
    by_cases many : 3≤q₄
    · exact Or.inr (Or.inr (Or.inr many))
    have ov := h.overlap (by omega)
    have fin := h.finals (by omega)
    rcases (show q₄=0 ∨ q₄=1 ∨ q₄=2 by omega) with rfl|rfl|rfl <;>
      simp [TwoFinalCuts.loss] at fin <;> omega
  have psplit : (prod ≤ 38 ∧ 16*vertices + 1205 ≤ 20*n₀ + 20*m₄ + 18*prod + 20*d) ∨ 39 ≤ prod := by
    by_cases small : prod ≤ 38
    · exact Or.inl ⟨small,codeSmall small⟩
    · exact Or.inr (by omega)
  have a2 : (2*H + 29 ≤ m₄ + t₀ + 2*prod) ∨ (2*H ≤ n₀ + m₄ + 4*prod + 36) := h.alt2
  have a3 : (2*H + 55 ≤ c + t₀ + 2*prod + r₉) ∨ (2*H ≤ c + n₀ + 4*prod + r₉ + 10) := h.alt3
  rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|hqa
  all_goals rcases h.alt1 with hp0|hp1
  all_goals rcases a2 with hca|hcb
  all_goals rcases a3 with hcc|hcd
  all_goals rcases h.alt4 with ⟨outside,large⟩|surplus
  all_goals rcases psplit with ⟨psmall,codeStrong⟩|pbig
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap389) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap389) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap389) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap389) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 50 pbig)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap389) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap389) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap389) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 hp0) (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap389) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 10 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 50 hp0) (Nat.mul_le_mul_left 14 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 1
    · by_cases cutLo1 : vertices ≤ 42
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) (Nat.mul_le_mul_left 2 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 5 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 cutLo1)))))
        omega
      · have cutHi1 : 43 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : n₀ ≤ 45
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 34 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 46 ≤ n₀ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : c ≤ 2
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo2)))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hspill) (Nat.mul_le_mul_left 8 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 8 cap389) (Nat.mul_le_mul_left 8 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 outside) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi0) (Nat.mul_le_mul_left 13 cutHi2)))))
          omega
      · have cutHi1 : 3 ≤ c := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap389) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 160 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 645 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 24 h.hspill))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve0) (Nat.mul_le_mul_left 12 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap389) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 10 surplus) (Nat.mul_le_mul_left 10 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 42
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) (Nat.mul_le_mul_left 2 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 5 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 43 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : q₁ ≤ 35
        · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo2)))
          omega
        · have cutHi2 : 36 ≤ q₁ := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.mul_le_mul_left 2 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 24 h.hspill))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve0) (Nat.mul_le_mul_left 12 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap389) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 10 surplus) (Nat.mul_le_mul_left 10 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 42
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) (Nat.mul_le_mul_left 2 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 5 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 cutLo0)))))
      omega
    · have cutHi0 : 43 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        by_cases cutLo2 : q₁ ≤ 35
        · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo2)))
          omega
        · have cutHi2 : 36 ≤ q₁ := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.mul_le_mul_left 2 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 24 h.hspill))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve0) (Nat.mul_le_mul_left 12 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap389) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 10 surplus) (Nat.mul_le_mul_left 10 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 1
    · by_cases cutLo1 : vertices ≤ 42
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap389) (Nat.mul_le_mul_left 2 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 5 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 cutLo1)))))
        omega
      · have cutHi1 : 43 ≤ vertices := by omega
        by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          by_cases cutLo3 : n₀ ≤ 45
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 34 cutLo0)) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutHi2) (Nat.mul_le_mul_left 20 cutLo3)))))
            omega
          · have cutHi3 : 46 ≤ n₀ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap389) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi2) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hspill) (Nat.mul_le_mul_left 8 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 8 cap389) (Nat.mul_le_mul_left 8 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 outside) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi0) (Nat.mul_le_mul_left 13 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 24 h.hspill))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve0) (Nat.mul_le_mul_left 12 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 24 cap389) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 10 surplus) (Nat.mul_le_mul_left 10 pbig)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 40 hp0) (Nat.mul_le_mul_left 80 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 1
    · by_cases cutLo1 : prod ≤ 39
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 36 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo0) (Nat.mul_le_mul_left 36 cutHi2)))))
          omega
      · have cutHi1 : 40 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo0) (Nat.mul_le_mul_left 40 cutHi1)))))
        omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : prod ≤ 39
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo0) (Nat.add_le_add cutLo1 (Nat.mul_le_mul_left 5 cutHi2))))
          omega
      · have cutHi1 : 44 ≤ vertices := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.he) (Nat.mul_le_mul_left 260 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 260 cap389) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 160 outside) (Nat.add_le_add (Nat.mul_le_mul_left 296 large) (Nat.mul_le_mul_left 468 cutHi1)))))
        omega
    · have cutHi0 : 40 ≤ prod := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi0) (Nat.mul_le_mul_left 160 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : prod ≤ 39
    · by_cases cutLo1 : vertices ≤ 43
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutLo0) (Nat.add_le_add cutLo1 (Nat.mul_le_mul_left 5 cutHi2))))
          omega
      · have cutHi1 : 44 ≤ vertices := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.he) (Nat.mul_le_mul_left 260 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 260 cap389) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 260 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 160 outside) (Nat.add_le_add (Nat.mul_le_mul_left 296 large) (Nat.mul_le_mul_left 468 cutHi1)))))
        omega
    · have cutHi0 : 40 ≤ prod := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 16 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutHi0) (Nat.mul_le_mul_left 160 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : c ≤ 1
    · by_cases cutLo1 : prod ≤ 39
      · by_cases cutLo2 : G ≤ 0
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 160 cutLo2)))))
          omega
        · have cutHi2 : 1 ≤ G := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 36 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo0) (Nat.mul_le_mul_left 36 cutHi2)))))
          omega
      · have cutHi1 : 40 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutLo0) (Nat.mul_le_mul_left 40 cutHi1)))))
        omega
    · have cutHi0 : 2 ≤ c := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 4 cutLo1)))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.mul_le_mul_left 316 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 412 h.he) (Nat.mul_le_mul_left 412 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 206 h.hreserve1) (Nat.mul_le_mul_left 412 cap389)) (Nat.add_le_add (Nat.mul_le_mul_left 716 h.hI) (Nat.mul_le_mul_left 380 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 304 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le d)) (Nat.mul_le_mul_left 19 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 412 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 736 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hgl) (Nat.mul_le_mul_left 32 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 8 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hgl) (Nat.mul_le_mul_left 32 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 8 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hgl) (Nat.mul_le_mul_left 32 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 8 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hgl) (Nat.mul_le_mul_left 32 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) code) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 8 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 8 hp0) (Nat.mul_le_mul_left 8 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 8 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 4 hp1)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 8 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 4 hp1)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 8 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 4 hp1)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap389) (Nat.mul_le_mul_left 8 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 16 h.hphys))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 4 hp1)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) codeStrong))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap389)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.mul_le_mul_left 9 surplus)))))
    omega
private theorem shallow450 (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 450) :
    Floor449Tiers.shallow p ≤ 389 := by
  obtain ⟨hlen,_,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨_,out,nd⟩ := noDup_outputs_of_valid col
  have t16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have t25 := RankLossResult.rank_loss_reads p hv 25
  have e0 := countGt_ge_sub 0 p.outputs out nd
  have e1 := countGt_ge_sub 1 p.outputs out nd
  have total := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) out
  unfold Floor449Tiers.shallow exitReadsAbove at *
  omega

theorem cost_ge_451 (p : Program) (hv : ValidMatmul4x4 p) : 451 ≤ p.cost := by
  by_cases h : p.cost ≤ 450
  · obtain ⟨freq,_,_,clean,counts⟩ := Floor449Census.program_counts p hv
    have hlimit := shallow450 p hv h
    obtain ⟨code,codeSmall⟩ := ComponentSupply.program_code_budget p hv
    exfalso
    exact impossible counts hlimit (by omega) (fun hs => by have b := codeSmall hs; omega)
  · omega

#print axioms cost_ge_451
end Matmul4x4.Proofs.Component450
