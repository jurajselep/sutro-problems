import Matmul4x4.Proofs.Floor449Census
import Matmul4x4.Proofs.ComponentSupply
namespace Matmul4x4.Proofs.Component449
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse Cap448FamilyProgram
set_option maxHeartbeats 30000000 in
private theorem impossible {limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix : Nat}
    (h : Floor449Census.Counts limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix)
    (hlimit : limit ≤ 388)
    (component : 22*vertices + 1800 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d)
    (componentSmall : prod ≤ 38 → 22*vertices + 1810 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d) : False := by
  have cap388 := Nat.le_trans h.hcap hlimit
  have qsplit : (q₄≤0 ∧ 0≤q₄ ∧ 96≤3*n₄+m₄ ∧ 43≤n₄+m₄) ∨
      (q₄≤1 ∧ 1≤q₄ ∧ 95≤3*n₄+m₄ ∧ 42≤n₄+m₄) ∨
      (q₄≤2 ∧ 2≤q₄ ∧ 92≤3*n₄+m₄ ∧ 39≤n₄+m₄) ∨ 3≤q₄ := by
    by_cases many : 3≤q₄
    · exact Or.inr (Or.inr (Or.inr many))
    have ov := h.overlap (by omega)
    have fin := h.finals (by omega)
    rcases (show q₄=0 ∨ q₄=1 ∨ q₄=2 by omega) with rfl|rfl|rfl <;>
      simp [TwoFinalCuts.loss] at fin <;> omega
  have psplit : (prod ≤ 38 ∧ 22*vertices + 1810 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d) ∨ 39 ≤ prod := by
    by_cases small : prod ≤ 38
    · exact Or.inl ⟨small,componentSmall small⟩
    · exact Or.inr (by omega)
  have a2 : (2*H + 29 ≤ m₄ + t₀ + 2*prod) ∨ (2*H ≤ n₀ + m₄ + 4*prod + 36) := h.alt2
  have a3 : (2*H + 55 ≤ c + t₀ + 2*prod + r₉) ∨ (2*H ≤ c + n₀ + 4*prod + r₉ + 10) := h.alt3
  rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|hqa
  all_goals rcases h.alt1 with hp0|hp1
  all_goals rcases a2 with hca|hcb
  all_goals rcases a3 with hcc|hcd
  all_goals rcases h.alt4 with ⟨outside,large⟩|surplus
  all_goals rcases psplit with ⟨psmall,strong⟩|pbig
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 25 large)))))
    omega
  · by_cases cutLo0 : prod ≤ 37
    · by_cases cutLo1 : vertices ≤ 47
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.mul_le_mul_left 4 cutLo1))))
        omega
      · have cutHi1 : 48 ≤ vertices := by omega
        by_cases cutLo2 : prod ≤ 36
        · by_cases cutLo3 : vertices ≤ 49
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 4 cutLo3))))
            omega
          · have cutHi3 : 50 ≤ vertices := by omega
            by_cases cutLo4 : prod ≤ 35
            · by_cases cutLo5 : vertices ≤ 51
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 52 ≤ vertices := by omega
                by_cases cutLo6 : prod ≤ 34
                · by_cases cutLo7 : vertices ≤ 53
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo6) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 54 ≤ vertices := by omega
                    by_cases cutLo8 : prod ≤ 33
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 7 (Nat.zero_le c))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hca) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.mul_le_mul_left 10 cutLo8)))))
                      omega
                    · have cutHi8 : 34 ≤ prod := by omega
                      by_cases cutLo9 : c ≤ 0
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi8) (Nat.mul_le_mul_left 60 cutLo9)))))
                        omega
                      · have cutHi9 : 1 ≤ c := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 4 hcc)) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutLo6) (Nat.mul_le_mul_left 7 cutHi9)))))
                        omega
                · have cutHi6 : 35 ≤ prod := by omega
                  by_cases cutLo7 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi6) (Nat.mul_le_mul_left 60 cutLo7)))))
                    omega
                  · have cutHi7 : 1 ≤ c := by omega
                    by_cases cutLo8 : vertices ≤ 52
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 53 ≤ vertices := by omega
                      by_cases cutLo9 : c ≤ 1
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi8) (Nat.mul_le_mul_left 60 cutLo9)))))
                        omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : G ≤ 0
                        · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi9 (Nat.mul_le_mul_left 4 cutLo10)))
                          omega
                        · have cutHi10 : 1 ≤ G := by omega
                          by_cases cutLo11 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo11))))
                            omega
                          · have cutHi11 : 54 ≤ vertices := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 150 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 75 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 150 cap388) (Nat.mul_le_mul_left 120 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 120 hcc) (Nat.mul_le_mul_left 60 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 49 cutHi6) (Nat.mul_le_mul_left 172 cutHi11)))))
                            omega
            · have cutHi4 : 36 ≤ prod := by omega
              by_cases cutLo5 : c ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.mul_le_mul_left 60 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ c := by omega
                by_cases cutLo6 : vertices ≤ 50
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 51 ≤ vertices := by omega
                  by_cases cutLo7 : G ≤ 0
                  · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo7)))
                    omega
                  · have cutHi7 : 1 ≤ G := by omega
                    by_cases cutLo8 : c ≤ 1
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi6) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 2 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 52 ≤ vertices := by omega
                        by_cases cutLo10 : c ≤ 2
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi9) (Nat.mul_le_mul_left 60 cutLo10)))))
                          omega
                        · have cutHi10 : 3 ≤ c := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 60 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 30 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41 surplus) (Nat.mul_le_mul_left 2 strong)) (Nat.add_le_add (Nat.mul_le_mul_left 25 cutHi4) (Nat.mul_le_mul_left 85 cutHi10)))))
                          omega
        · have cutHi2 : 37 ≤ prod := by omega
          by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong)) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.mul_le_mul_left 240 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : vertices ≤ 49
            · by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo5) (Nat.mul_le_mul_left 52 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo4) (Nat.mul_le_mul_left 5 cutHi5))))
                omega
            · have cutHi4 : 50 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 60 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hvc9) (Nat.mul_le_mul_left 30 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 surplus) (Nat.mul_le_mul_left 2 strong)) (Nat.add_le_add (Nat.mul_le_mul_left 161 cutHi2) (Nat.mul_le_mul_left 68 cutHi4)))))
              omega
    · have cutHi0 : 38 ≤ prod := by omega
      by_cases cutLo1 : vertices ≤ 46
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hl9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 2 cutLo1)))))
        omega
      · have cutHi1 : 47 ≤ vertices := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi0) (Nat.mul_le_mul_left 4 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 25 large)))))
    omega
  · by_cases cutLo0 : prod ≤ 37
    · by_cases cutLo1 : vertices ≤ 47
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.mul_le_mul_left 4 cutLo1))))
        omega
      · have cutHi1 : 48 ≤ vertices := by omega
        by_cases cutLo2 : prod ≤ 36
        · by_cases cutLo3 : vertices ≤ 49
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 4 cutLo3))))
            omega
          · have cutHi3 : 50 ≤ vertices := by omega
            by_cases cutLo4 : prod ≤ 35
            · by_cases cutLo5 : vertices ≤ 51
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 52 ≤ vertices := by omega
                by_cases cutLo6 : prod ≤ 34
                · by_cases cutLo7 : vertices ≤ 53
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo6) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 54 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 4 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hv4) (Nat.mul_le_mul_left 13 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 8 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 12 cutHi7)))))
                    omega
                · have cutHi6 : 35 ≤ prod := by omega
                  by_cases cutLo7 : vertices ≤ 52
                  · by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi6) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo7) (Nat.mul_le_mul_left 5 cutHi8))))
                      omega
                  · have cutHi7 : 53 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap388) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi6) (Nat.mul_le_mul_left 14 cutHi7)))))
                    omega
            · have cutHi4 : 36 ≤ prod := by omega
              by_cases cutLo5 : vertices ≤ 51
              · by_cases cutLo6 : c ≤ 1
                · by_cases cutLo7 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.mul_le_mul_left 60 cutLo7)))))
                    omega
                  · have cutHi7 : 1 ≤ c := by omega
                    by_cases cutLo8 : vertices ≤ 50
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 51 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo6) (Nat.mul_le_mul_left 52 cutHi8)))))
                      omega
                · have cutHi6 : 2 ≤ c := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 5 cutHi6))))
                  omega
              · have cutHi5 : 52 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap388) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi4) (Nat.mul_le_mul_left 14 cutHi5)))))
                omega
        · have cutHi2 : 37 ≤ prod := by omega
          by_cases cutLo3 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong)) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.mul_le_mul_left 240 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ G := by omega
            by_cases cutLo4 : vertices ≤ 49
            · by_cases cutLo5 : c ≤ 1
              · by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi3) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo5) (Nat.mul_le_mul_left 52 cutHi6)))))
                  omega
              · have cutHi5 : 2 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo4) (Nat.mul_le_mul_left 5 cutHi5))))
                omega
            · have cutHi4 : 50 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 60 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hvc9) (Nat.mul_le_mul_left 30 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 surplus) (Nat.mul_le_mul_left 2 strong)) (Nat.add_le_add (Nat.mul_le_mul_left 161 cutHi2) (Nat.mul_le_mul_left 68 cutHi4)))))
              omega
    · have cutHi0 : 38 ≤ prod := by omega
      by_cases cutLo1 : vertices ≤ 46
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hl9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 2 cutLo1)))))
        omega
      · have cutHi1 : 47 ≤ vertices := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi0) (Nat.mul_le_mul_left 4 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 25 large)))))
    omega
  · by_cases cutLo0 : prod ≤ 37
    · by_cases cutLo1 : vertices ≤ 47
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.mul_le_mul_left 4 cutLo1))))
        omega
      · have cutHi1 : 48 ≤ vertices := by omega
        by_cases cutLo2 : prod ≤ 36
        · by_cases cutLo3 : vertices ≤ 49
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 4 cutLo3))))
            omega
          · have cutHi3 : 50 ≤ vertices := by omega
            by_cases cutLo4 : prod ≤ 35
            · by_cases cutLo5 : vertices ≤ 51
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 52 ≤ vertices := by omega
                by_cases cutLo6 : prod ≤ 34
                · by_cases cutLo7 : vertices ≤ 53
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo6) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 54 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 8 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hv4) (Nat.mul_le_mul_left 2 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 (Nat.zero_le c)) (Nat.mul_le_mul_left 8 hcb)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 12 cutHi7)))))
                    omega
                · have cutHi6 : 35 ≤ prod := by omega
                  by_cases cutLo7 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi6) (Nat.mul_le_mul_left 60 cutLo7)))))
                    omega
                  · have cutHi7 : 1 ≤ c := by omega
                    by_cases cutLo8 : vertices ≤ 52
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 53 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap388) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hv9) (Nat.mul_le_mul_left 2 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hcb) (Nat.mul_le_mul_left 4 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi6) (Nat.mul_le_mul_left 14 cutHi8)))))
                      omega
            · have cutHi4 : 36 ≤ prod := by omega
              by_cases cutLo5 : c ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.mul_le_mul_left 60 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ c := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 50
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 51 ≤ vertices := by omega
                    by_cases cutLo8 : c ≤ 1
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi7) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 2 ≤ c := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap388) (Nat.mul_le_mul_left 2 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 2 hcb))) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo2) (Nat.mul_le_mul_left 7 cutHi8)))))
                      omega
        · have cutHi2 : 37 ≤ prod := by omega
          by_cases cutLo3 : c ≤ 1
          · by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.mul_le_mul_left 60 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : vertices ≤ 48
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 49 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo3) (Nat.mul_le_mul_left 52 cutHi5)))))
                omega
          · have cutHi3 : 2 ≤ c := by omega
            by_cases cutLo4 : G ≤ 0
            · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi3 (Nat.mul_le_mul_left 4 cutLo4)))
              omega
            · have cutHi4 : 1 ≤ G := by omega
              by_cases cutLo5 : vertices ≤ 49
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi3) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 50 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 60 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hvc9) (Nat.mul_le_mul_left 30 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 surplus) (Nat.mul_le_mul_left 2 strong)) (Nat.add_le_add (Nat.mul_le_mul_left 161 cutHi2) (Nat.mul_le_mul_left 68 cutHi5)))))
                omega
    · have cutHi0 : 38 ≤ prod := by omega
      by_cases cutLo1 : vertices ≤ 46
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hl9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 2 cutLo1)))))
        omega
      · have cutHi1 : 47 ≤ vertices := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi0) (Nat.mul_le_mul_left 4 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 25 large)))))
    omega
  · by_cases cutLo0 : prod ≤ 37
    · by_cases cutLo1 : vertices ≤ 47
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.mul_le_mul_left 4 cutLo1))))
        omega
      · have cutHi1 : 48 ≤ vertices := by omega
        by_cases cutLo2 : prod ≤ 36
        · by_cases cutLo3 : vertices ≤ 49
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.mul_le_mul_left 4 cutLo3))))
            omega
          · have cutHi3 : 50 ≤ vertices := by omega
            by_cases cutLo4 : prod ≤ 35
            · by_cases cutLo5 : vertices ≤ 51
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 52 ≤ vertices := by omega
                by_cases cutLo6 : c ≤ 0
                · by_cases cutLo7 : prod ≤ 34
                  · by_cases cutLo8 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 54 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 4 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hv4) (Nat.mul_le_mul_left 13 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 8 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 12 cutHi8)))))
                      omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo6) (Nat.mul_le_mul_left 109 cutHi7)))))
                    omega
                · have cutHi6 : 1 ≤ c := by omega
                  by_cases cutLo7 : vertices ≤ 52
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo4) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 53 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 16 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hvc9) (Nat.mul_le_mul_left 8 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi6) (Nat.mul_le_mul_left 12 cutHi7)))))
                    omega
            · have cutHi4 : 36 ≤ prod := by omega
              by_cases cutLo5 : c ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.mul_le_mul_left 60 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ c := by omega
                by_cases cutLo6 : G ≤ 0
                · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi5 (Nat.mul_le_mul_left 4 cutLo6)))
                  omega
                · have cutHi6 : 1 ≤ G := by omega
                  by_cases cutLo7 : vertices ≤ 50
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo2) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 51 ≤ vertices := by omega
                    by_cases cutLo8 : c ≤ 1
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi7) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 2 ≤ c := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 2 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo2) (Nat.mul_le_mul_left 7 cutHi8)))))
                      omega
        · have cutHi2 : 37 ≤ prod := by omega
          by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi1) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.mul_le_mul_left 60 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            by_cases cutLo4 : G ≤ 0
            · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi3 (Nat.mul_le_mul_left 4 cutLo4)))
              omega
            · have cutHi4 : 1 ≤ G := by omega
              by_cases cutLo5 : vertices ≤ 48
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi3) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 49 ≤ vertices := by omega
                by_cases cutLo6 : c ≤ 1
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi5) (Nat.mul_le_mul_left 60 cutLo6)))))
                  omega
                · have cutHi6 : 2 ≤ c := by omega
                  by_cases cutLo7 : vertices ≤ 49
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo0) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 50 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 60 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hvc9) (Nat.mul_le_mul_left 30 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 surplus) (Nat.mul_le_mul_left 2 strong)) (Nat.add_le_add (Nat.mul_le_mul_left 161 cutHi2) (Nat.mul_le_mul_left 68 cutHi7)))))
                    omega
    · have cutHi0 : 38 ≤ prod := by omega
      by_cases cutLo1 : vertices ≤ 46
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hl9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add surplus (Nat.add_le_add cutHi0 (Nat.mul_le_mul_left 2 cutLo1)))))
        omega
      · have cutHi1 : 47 ≤ vertices := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi0) (Nat.mul_le_mul_left 4 cutHi1)))))
        omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 cap388) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 8 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 16 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 cutLo0)))))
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
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 7 (Nat.zero_le c))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hcc) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.mul_le_mul_left 10 cutLo9)))))
                        omega
                      · have cutHi9 : 34 ≤ prod := by omega
                        by_cases cutLo10 : c ≤ 0
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi8) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi9) (Nat.mul_le_mul_left 60 cutLo10)))))
                          omega
                        · have cutHi10 : 1 ≤ c := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 4 hcc)) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutLo7) (Nat.mul_le_mul_left 7 cutHi10)))))
                          omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi7) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 52
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 53 ≤ vertices := by omega
                        by_cases cutLo10 : c ≤ 1
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi7) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi9) (Nat.mul_le_mul_left 60 cutLo10)))))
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
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 150 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 75 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 150 cap388) (Nat.mul_le_mul_left 120 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 120 hcc) (Nat.mul_le_mul_left 60 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 49 cutHi7) (Nat.mul_le_mul_left 172 cutHi12)))))
                              omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.mul_le_mul_left 60 cutLo6)))))
                  omega
                · have cutHi6 : 1 ≤ c := by omega
                  by_cases cutLo7 : vertices ≤ 50
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 51 ≤ vertices := by omega
                    by_cases cutLo8 : G ≤ 0
                    · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi6 (Nat.mul_le_mul_left 4 cutLo8)))
                      omega
                    · have cutHi8 : 1 ≤ G := by omega
                      by_cases cutLo9 : c ≤ 1
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi7) (Nat.mul_le_mul_left 60 cutLo9)))))
                        omega
                      · have cutHi9 : 2 ≤ c := by omega
                        by_cases cutLo10 : vertices ≤ 51
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi9) (Nat.mul_le_mul_left 4 cutLo10))))
                          omega
                        · have cutHi10 : 52 ≤ vertices := by omega
                          by_cases cutLo11 : c ≤ 2
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi10) (Nat.mul_le_mul_left 60 cutLo11)))))
                            omega
                          · have cutHi11 : 3 ≤ c := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 60 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 30 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41 surplus) (Nat.mul_le_mul_left 2 strong)) (Nat.add_le_add (Nat.mul_le_mul_left 25 cutHi5) (Nat.mul_le_mul_left 85 cutHi11)))))
                            omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : G ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong)) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.mul_le_mul_left 240 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ G := by omega
              by_cases cutLo5 : vertices ≤ 49
              · by_cases cutLo6 : c ≤ 1
                · by_cases cutLo7 : vertices ≤ 48
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutHi4) (Nat.mul_le_mul_left 4 cutLo7))))
                    omega
                  · have cutHi7 : 49 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo6) (Nat.mul_le_mul_left 52 cutHi7)))))
                    omega
                · have cutHi6 : 2 ≤ c := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo5) (Nat.mul_le_mul_left 5 cutHi6))))
                  omega
              · have cutHi5 : 50 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi3) (Nat.mul_le_mul_left 4 cutHi5)))))
                omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : vertices ≤ 46
        · by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi1) (Nat.mul_le_mul_left 60 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo2) (Nat.mul_le_mul_left 5 cutHi3))))
            omega
        · have cutHi2 : 47 ≤ vertices := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi1) (Nat.mul_le_mul_left 4 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 8 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 16 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 cutLo0)))))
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
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 4 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hv4) (Nat.mul_le_mul_left 13 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 8 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 12 cutHi8)))))
                      omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : vertices ≤ 52
                    · by_cases cutLo9 : c ≤ 0
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi7) (Nat.mul_le_mul_left 60 cutLo9)))))
                        omega
                      · have cutHi9 : 1 ≤ c := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo8) (Nat.mul_le_mul_left 5 cutHi9))))
                        omega
                    · have cutHi8 : 53 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap388) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi8)))))
                      omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : vertices ≤ 51
                · by_cases cutLo7 : c ≤ 1
                  · by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 50
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 51 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo7) (Nat.mul_le_mul_left 52 cutHi9)))))
                        omega
                  · have cutHi7 : 2 ≤ c := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo3) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo6) (Nat.mul_le_mul_left 5 cutHi7))))
                    omega
                · have cutHi6 : 52 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap388) (Nat.mul_le_mul_left 3 h.hm9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi5) (Nat.mul_le_mul_left 14 cutHi6)))))
                  omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.mul_le_mul_left 60 cutLo4)))))
              omega
            · have cutHi4 : 1 ≤ c := by omega
              by_cases cutLo5 : vertices ≤ 48
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo5))))
                omega
              · have cutHi5 : 49 ≤ vertices := by omega
                by_cases cutLo6 : c ≤ 1
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi5) (Nat.mul_le_mul_left 60 cutLo6)))))
                  omega
                · have cutHi6 : 2 ≤ c := by omega
                  by_cases cutLo7 : G ≤ 0
                  · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi6 (Nat.mul_le_mul_left 4 cutLo7)))
                    omega
                  · have cutHi7 : 1 ≤ G := by omega
                    by_cases cutLo8 : vertices ≤ 49
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi6) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 50 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi3) (Nat.mul_le_mul_left 4 cutHi8)))))
                      omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : vertices ≤ 46
        · by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi1) (Nat.mul_le_mul_left 60 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo2) (Nat.mul_le_mul_left 5 cutHi3))))
            omega
        · have cutHi2 : 47 ≤ vertices := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi1) (Nat.mul_le_mul_left 4 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 8 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 16 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 cutLo0)))))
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
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 8 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hv9) (Nat.mul_le_mul_left 2 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 (Nat.zero_le c)) (Nat.mul_le_mul_left 8 hcb)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 12 cutHi8)))))
                      omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi7) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 52
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 53 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap388) (Nat.mul_le_mul_left 10 h.hf4)))) (Nat.add_le_add (Nat.add_le_add h.hm9 (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv9) (Nat.mul_le_mul_left 9 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hcb) (Nat.mul_le_mul_left 8 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutHi7) (Nat.mul_le_mul_left 28 cutHi9)))))
                        omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.mul_le_mul_left 60 cutLo6)))))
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
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi8) (Nat.mul_le_mul_left 60 cutLo9)))))
                        omega
                      · have cutHi9 : 2 ≤ c := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap388) (Nat.mul_le_mul_left 2 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 2 hcb))) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo3) (Nat.mul_le_mul_left 7 cutHi9)))))
                        omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 1
            · by_cases cutLo5 : c ≤ 0
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.mul_le_mul_left 60 cutLo5)))))
                omega
              · have cutHi5 : 1 ≤ c := by omega
                by_cases cutLo6 : vertices ≤ 48
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi5) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 49 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutLo4) (Nat.mul_le_mul_left 52 cutHi6)))))
                  omega
            · have cutHi4 : 2 ≤ c := by omega
              by_cases cutLo5 : G ≤ 0
              · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutHi4 (Nat.mul_le_mul_left 4 cutLo5)))
                omega
              · have cutHi5 : 1 ≤ G := by omega
                by_cases cutLo6 : vertices ≤ 49
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi4) (Nat.mul_le_mul_left 4 cutLo6))))
                  omega
                · have cutHi6 : 50 ≤ vertices := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi3) (Nat.mul_le_mul_left 4 cutHi6)))))
                  omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : vertices ≤ 46
        · by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi1) (Nat.mul_le_mul_left 60 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo2) (Nat.mul_le_mul_left 5 cutHi3))))
            omega
        · have cutHi2 : 47 ≤ vertices := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi1) (Nat.mul_le_mul_left 4 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : vertices ≤ 43
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) h.hgl))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo0)))))
      omega
    · have cutHi0 : 44 ≤ vertices := by omega
      by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add outside (Nat.add_le_add large (Nat.mul_le_mul_left 3 cutHi1)))))
        omega
  · by_cases cutLo0 : vertices ≤ 45
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 8 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 16 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 cutLo0)))))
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
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hspill) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 cap388) (Nat.mul_le_mul_left 16 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hvc9) (Nat.mul_le_mul_left 13 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 8 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 12 cutHi8)))))
                      omega
                  · have cutHi7 : 35 ≤ prod := by omega
                    by_cases cutLo8 : c ≤ 0
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi6) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi7) (Nat.mul_le_mul_left 60 cutLo8)))))
                      omega
                    · have cutHi8 : 1 ≤ c := by omega
                      by_cases cutLo9 : vertices ≤ 52
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo5) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi8) (Nat.mul_le_mul_left 4 cutLo9))))
                        omega
                      · have cutHi9 : 53 ≤ vertices := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap388) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 5 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 4 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi7) (Nat.mul_le_mul_left 14 cutHi9)))))
                        omega
              · have cutHi5 : 36 ≤ prod := by omega
                by_cases cutLo6 : c ≤ 0
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi4) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.mul_le_mul_left 60 cutLo6)))))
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
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi5) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi8) (Nat.mul_le_mul_left 60 cutLo9)))))
                        omega
                      · have cutHi9 : 2 ≤ c := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 2 hcd))) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutLo3) (Nat.mul_le_mul_left 7 cutHi9)))))
                        omega
          · have cutHi3 : 37 ≤ prod := by omega
            by_cases cutLo4 : c ≤ 0
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi2) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.mul_le_mul_left 60 cutLo4)))))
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
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi3) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi6) (Nat.mul_le_mul_left 60 cutLo7)))))
                    omega
                  · have cutHi7 : 2 ≤ c := by omega
                    by_cases cutLo8 : vertices ≤ 49
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutLo1) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutHi7) (Nat.mul_le_mul_left 4 cutLo8))))
                      omega
                    · have cutHi8 : 50 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi3) (Nat.mul_le_mul_left 4 cutHi8)))))
                      omega
      · have cutHi1 : 38 ≤ prod := by omega
        by_cases cutLo2 : vertices ≤ 46
        · by_cases cutLo3 : c ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hv9) strong) (Nat.add_le_add (Nat.mul_le_mul_left 52 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi1) (Nat.mul_le_mul_left 60 cutLo3)))))
            omega
          · have cutHi3 : 1 ≤ c := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutLo2) (Nat.mul_le_mul_left 5 cutHi3))))
            omega
        · have cutHi2 : 47 ≤ vertices := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hphys) (Nat.mul_le_mul_left 12 surplus))) (Nat.add_le_add strong (Nat.add_le_add (Nat.mul_le_mul_left 13 cutHi1) (Nat.mul_le_mul_left 4 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.hspill) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 28 (Nat.zero_le d)) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 20 surplus) (Nat.mul_le_mul_left 75 pbig)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hc1) (Nat.mul_le_mul_left 270 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 270 h.hreserve0) (Nat.mul_le_mul_left 135 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 270 cap388) (Nat.mul_le_mul_left 402 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 180 h.hf9) (Nat.mul_le_mul_left 45 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 90 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 6 component) (Nat.mul_le_mul_left 270 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 hqov) (Nat.mul_le_mul_left 251 hp0)) (Nat.add_le_add outside (Nat.mul_le_mul_left 403 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.he) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 28 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 58 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hc1) (Nat.mul_le_mul_left 270 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 270 h.hreserve0) (Nat.mul_le_mul_left 135 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 270 cap388) (Nat.mul_le_mul_left 402 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 180 h.hf9) (Nat.mul_le_mul_left 45 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 90 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 6 component) (Nat.mul_le_mul_left 270 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 hqov) (Nat.mul_le_mul_left 251 hp0)) (Nat.add_le_add outside (Nat.mul_le_mul_left 403 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.he) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 28 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 58 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 90 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hreserve0) (Nat.mul_le_mul_left 45 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 134 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 2 component) (Nat.mul_le_mul_left 90 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 85 hp0)) (Nat.add_le_add cutLo0 (Nat.mul_le_mul_left 134 cutHi1)))))
        omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1440 h.hc1) (Nat.mul_le_mul_left 1440 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 960 h.hr9) (Nat.mul_le_mul_left 1440 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 720 h.hreserve1) (Nat.mul_le_mul_left 1440 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 501 h.hgl) (Nat.mul_le_mul_left 1184 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hl9) (Nat.mul_le_mul_left 704 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 1440 (Nat.zero_le d)) (Nat.mul_le_mul_left 32 component))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1440 hqb) (Nat.mul_le_mul_left 480 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 820 outside) (Nat.mul_le_mul_left 1985 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.he) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 28 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 58 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · by_cases cutLo0 : c ≤ 2
    · by_cases cutLo1 : G ≤ 0
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 5 hp0) (Nat.mul_le_mul_left 10 cutLo1)))))
        omega
      · have cutHi1 : 1 ≤ G := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 90 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hreserve0) (Nat.mul_le_mul_left 45 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 cap388) (Nat.mul_le_mul_left 134 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 2 component) (Nat.mul_le_mul_left 90 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 85 hp0)) (Nat.add_le_add cutLo0 (Nat.mul_le_mul_left 134 cutHi1)))))
        omega
    · have cutHi0 : 3 ≤ c := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1440 h.hc1) (Nat.mul_le_mul_left 1440 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 960 h.hr9) (Nat.mul_le_mul_left 1440 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 720 h.hreserve1) (Nat.mul_le_mul_left 1440 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 501 h.hgl) (Nat.mul_le_mul_left 1184 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hl9) (Nat.mul_le_mul_left 704 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 1440 (Nat.zero_le d)) (Nat.mul_le_mul_left 32 component))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1440 hqb) (Nat.mul_le_mul_left 480 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 820 outside) (Nat.mul_le_mul_left 1985 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 58 h.he) (Nat.mul_le_mul_left 58 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h.hreserve1) (Nat.mul_le_mul_left 58 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 14 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 28 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 58 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 13 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 75 hp0) (Nat.mul_le_mul_left 20 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 2 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : vertices ≤ 43
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 h.hc1) (Nat.mul_le_mul_left 128 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 128 h.hreserve0) (Nat.mul_le_mul_left 64 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 cap388) (Nat.mul_le_mul_left 275 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 49 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 147 h.hphys) (Nat.mul_le_mul_left 98 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 128 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 83 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 275 cutHi0) (Nat.mul_le_mul_left 125 cutLo1)))))
        omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : n₀ ≤ 46
          · by_cases cutLo4 : q₁ ≤ 35
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo4)))
              omega
            · have cutHi4 : 36 ≤ q₁ := by omega
              by_cases cutLo5 : n₁ ≤ 30
              · by_cases cutLo6 : n₀ ≤ 45
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.mul_le_mul_left 120 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve0) (Nat.mul_le_mul_left 60 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hl9) (Nat.mul_le_mul_left 4 component)) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 49 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 169 cutHi0) (Nat.mul_le_mul_left 88 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 153 cutLo2) (Nat.mul_le_mul_left 120 cutLo6)))))
                  omega
                · have cutHi6 : 46 ≤ n₀ := by omega
                  by_cases cutLo7 : t₀ ≤ 195
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) component))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 84 large) (Nat.mul_le_mul_left 40 cutHi0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 cutHi1) (Nat.mul_le_mul_left 30 cutHi4)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi6) (Nat.mul_le_mul_left 30 cutLo7)))))
                    omega
                  · have cutHi7 : 196 ≤ t₀ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add h.hI (Nat.add_le_add h.hf9 (Nat.mul_le_mul_left 3 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
              · have cutHi5 : 31 ≤ n₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 cap388))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi4) (Nat.mul_le_mul_left 6 cutHi5)))))
                omega
          · have cutHi3 : 47 ≤ n₀ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
        · have cutHi2 : 2 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 component) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 109 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 208 cutHi1) (Nat.mul_le_mul_left 87 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 64 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 64 cap388) (Nat.mul_le_mul_left 64 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 17 (Nat.zero_le c)) (Nat.mul_le_mul_left 64 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hca) (Nat.add_le_add (Nat.mul_le_mul_left 29 surplus) (Nat.mul_le_mul_left 2 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 2 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : vertices ≤ 43
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 h.hc1) (Nat.mul_le_mul_left 128 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 128 h.hreserve0) (Nat.mul_le_mul_left 64 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 cap388) (Nat.mul_le_mul_left 275 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 49 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 147 h.hphys) (Nat.mul_le_mul_left 98 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 128 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 83 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 275 cutHi0) (Nat.mul_le_mul_left 125 cutLo1)))))
        omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : n₀ ≤ 46
          · by_cases cutLo4 : q₁ ≤ 35
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo4)))
              omega
            · have cutHi4 : 36 ≤ q₁ := by omega
              by_cases cutLo5 : n₁ ≤ 30
              · by_cases cutLo6 : n₀ ≤ 45
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.mul_le_mul_left 120 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve0) (Nat.mul_le_mul_left 60 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hl9) (Nat.mul_le_mul_left 4 component)) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 49 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 169 cutHi0) (Nat.mul_le_mul_left 88 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 153 cutLo2) (Nat.mul_le_mul_left 120 cutLo6)))))
                  omega
                · have cutHi6 : 46 ≤ n₀ := by omega
                  by_cases cutLo7 : t₀ ≤ 195
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) component))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 84 large) (Nat.mul_le_mul_left 40 cutHi0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 cutHi1) (Nat.mul_le_mul_left 30 cutHi4)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi6) (Nat.mul_le_mul_left 30 cutLo7)))))
                    omega
                  · have cutHi7 : 196 ≤ t₀ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add h.hI (Nat.add_le_add h.hf9 (Nat.mul_le_mul_left 3 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
              · have cutHi5 : 31 ≤ n₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 cap388))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi4) (Nat.mul_le_mul_left 6 cutHi5)))))
                omega
          · have cutHi3 : 47 ≤ n₀ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
        · have cutHi2 : 2 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 component) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 109 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 208 cutHi1) (Nat.mul_le_mul_left 87 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 200 h.he) (Nat.mul_le_mul_left 200 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h.hreserve1) (Nat.mul_le_mul_left 200 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf4) (Nat.mul_le_mul_left 180 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hqb) (Nat.mul_le_mul_left 10 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 93 surplus) (Nat.mul_le_mul_left 6 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 2 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : vertices ≤ 43
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 h.hc1) (Nat.mul_le_mul_left 128 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 128 h.hreserve0) (Nat.mul_le_mul_left 64 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 cap388) (Nat.mul_le_mul_left 275 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 49 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 147 h.hphys) (Nat.mul_le_mul_left 98 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 128 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 83 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 275 cutHi0) (Nat.mul_le_mul_left 125 cutLo1)))))
        omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : n₀ ≤ 46
          · by_cases cutLo4 : q₁ ≤ 35
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo4)))
              omega
            · have cutHi4 : 36 ≤ q₁ := by omega
              by_cases cutLo5 : n₁ ≤ 30
              · by_cases cutLo6 : n₀ ≤ 45
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.mul_le_mul_left 120 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve0) (Nat.mul_le_mul_left 60 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hl9) (Nat.mul_le_mul_left 4 component)) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 49 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 169 cutHi0) (Nat.mul_le_mul_left 88 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 153 cutLo2) (Nat.mul_le_mul_left 120 cutLo6)))))
                  omega
                · have cutHi6 : 46 ≤ n₀ := by omega
                  by_cases cutLo7 : t₀ ≤ 195
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) component))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 84 large) (Nat.mul_le_mul_left 40 cutHi0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 cutHi1) (Nat.mul_le_mul_left 30 cutHi4)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi6) (Nat.mul_le_mul_left 30 cutLo7)))))
                    omega
                  · have cutHi7 : 196 ≤ t₀ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add h.hI (Nat.add_le_add h.hf9 (Nat.mul_le_mul_left 3 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
              · have cutHi5 : 31 ≤ n₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 cap388))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi4) (Nat.mul_le_mul_left 6 cutHi5)))))
                omega
          · have cutHi3 : 47 ≤ n₀ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
        · have cutHi2 : 2 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 component) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 109 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 208 cutHi1) (Nat.mul_le_mul_left 87 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 200 h.he) (Nat.mul_le_mul_left 200 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h.hreserve1) (Nat.mul_le_mul_left 200 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hf4) (Nat.mul_le_mul_left 190 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hqb) (Nat.mul_le_mul_left 10 hcb)) (Nat.add_le_add (Nat.mul_le_mul_left 93 surplus) (Nat.mul_le_mul_left 6 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 2 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 20 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      by_cases cutLo1 : vertices ≤ 43
      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 h.hc1) (Nat.mul_le_mul_left 128 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 128 h.hreserve0) (Nat.mul_le_mul_left 64 h.hreserve1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 cap388) (Nat.mul_le_mul_left 275 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.mul_le_mul_left 49 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 147 h.hphys) (Nat.mul_le_mul_left 98 (Nat.zero_le d))) (Nat.add_le_add component (Nat.mul_le_mul_left 128 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 hqov) (Nat.mul_le_mul_left 83 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 275 cutHi0) (Nat.mul_le_mul_left 125 cutLo1)))))
        omega
      · have cutHi1 : 44 ≤ vertices := by omega
        by_cases cutLo2 : c ≤ 1
        · by_cases cutLo3 : n₀ ≤ 46
          · by_cases cutLo4 : q₁ ≤ 35
            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutLo4)))
              omega
            · have cutHi4 : 36 ≤ q₁ := by omega
              by_cases cutLo5 : n₁ ≤ 30
              · by_cases cutLo6 : n₀ ≤ 45
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.mul_le_mul_left 120 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve0) (Nat.mul_le_mul_left 60 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hl9) (Nat.mul_le_mul_left 4 component)) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 49 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 169 cutHi0) (Nat.mul_le_mul_left 88 cutHi1)) (Nat.add_le_add (Nat.mul_le_mul_left 153 cutLo2) (Nat.mul_le_mul_left 120 cutLo6)))))
                  omega
                · have cutHi6 : 46 ≤ n₀ := by omega
                  by_cases cutLo7 : t₀ ≤ 195
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) component))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 84 large) (Nat.mul_le_mul_left 40 cutHi0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 cutHi1) (Nat.mul_le_mul_left 30 cutHi4)) (Nat.add_le_add (Nat.mul_le_mul_left 30 cutHi6) (Nat.mul_le_mul_left 30 cutLo7)))))
                    omega
                  · have cutHi7 : 196 ≤ t₀ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap388))) (Nat.add_le_add h.hI (Nat.add_le_add h.hf9 (Nat.mul_le_mul_left 3 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) outside)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutHi1) (Nat.mul_le_mul_left 4 cutHi7)))))
                    omega
              · have cutHi5 : 31 ≤ n₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 cap388))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) (Nat.mul_le_mul_left 6 hqb)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hqfinal) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 large))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutHi4) (Nat.mul_le_mul_left 6 cutHi5)))))
                omega
          · have cutHi3 : 47 ≤ n₀ := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap388) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutHi0) (Nat.mul_le_mul_left 2 cutHi3)))))
            omega
        · have cutHi2 : 2 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 120 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 120 cap388) (Nat.mul_le_mul_left 120 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 component) (Nat.add_le_add (Nat.mul_le_mul_left 120 hqb) (Nat.mul_le_mul_left 109 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 109 cutHi0) (Nat.add_le_add (Nat.mul_le_mul_left 208 cutHi1) (Nat.mul_le_mul_left 87 cutHi2)))))
          omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 200 h.he) (Nat.mul_le_mul_left 200 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h.hreserve1) (Nat.mul_le_mul_left 200 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf4) (Nat.mul_le_mul_left 180 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hqb) (Nat.mul_le_mul_left 10 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 93 surplus) (Nat.mul_le_mul_left 6 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hgl) (Nat.mul_le_mul_left 48 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.mul_le_mul_left 22 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) component) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 13 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add component (Nat.mul_le_mul_left 30 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 13 hp0) (Nat.mul_le_mul_left 12 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hgl) (Nat.mul_le_mul_left 48 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.mul_le_mul_left 22 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) component) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 13 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add component (Nat.mul_le_mul_left 30 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 13 hp0) (Nat.mul_le_mul_left 12 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hgl) (Nat.mul_le_mul_left 48 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.mul_le_mul_left 22 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) component) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 13 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add component (Nat.mul_le_mul_left 30 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 13 hp0) (Nat.mul_le_mul_left 12 surplus)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hgl) (Nat.mul_le_mul_left 48 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.mul_le_mul_left 22 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) component) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 13 hp0)))))
    omega
  · have impossible := (Nat.add_le_add hp0 psmall)
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add component (Nat.mul_le_mul_left 30 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 13 hp0) (Nat.mul_le_mul_left 12 surplus)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 60 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 52 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 240 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hr9) (Nat.mul_le_mul_left 60 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h.hI) (Nat.mul_le_mul_left 43 h.hf9)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 17 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 component) (Nat.mul_le_mul_left 60 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 11 outside) (Nat.mul_le_mul_left 98 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 64 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 64 cap388) (Nat.mul_le_mul_left 64 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 17 (Nat.zero_le c)) (Nat.mul_le_mul_left 64 hqa))) (Nat.add_le_add (Nat.mul_le_mul_left 4 hca) (Nat.add_le_add (Nat.mul_le_mul_left 29 surplus) (Nat.mul_le_mul_left 2 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 60 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 52 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 240 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hr9) (Nat.mul_le_mul_left 60 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h.hI) (Nat.mul_le_mul_left 43 h.hf9)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 17 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 component) (Nat.mul_le_mul_left 60 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 11 outside) (Nat.mul_le_mul_left 98 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 200 h.he) (Nat.mul_le_mul_left 200 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h.hreserve1) (Nat.mul_le_mul_left 200 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf4) (Nat.mul_le_mul_left 180 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hqa) (Nat.mul_le_mul_left 10 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 93 surplus) (Nat.mul_le_mul_left 6 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 60 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 52 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 240 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hr9) (Nat.mul_le_mul_left 60 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h.hI) (Nat.mul_le_mul_left 43 h.hf9)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 17 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 component) (Nat.mul_le_mul_left 60 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 11 outside) (Nat.mul_le_mul_left 98 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 200 h.he) (Nat.mul_le_mul_left 200 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h.hreserve1) (Nat.mul_le_mul_left 200 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hf4) (Nat.mul_le_mul_left 190 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hqa) (Nat.mul_le_mul_left 10 hcb)) (Nat.add_le_add (Nat.mul_le_mul_left 93 surplus) (Nat.mul_le_mul_left 6 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
  · have impossible := (Nat.add_le_add large psmall)
    omega
  · by_cases cutLo0 : G ≤ 0
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 60 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) component)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.mul_le_mul_left 52 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 240 cutLo0)))))
      omega
    · have cutHi0 : 1 ≤ G := by omega
      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h.hr9) (Nat.mul_le_mul_left 60 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap388)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h.hI) (Nat.mul_le_mul_left 43 h.hf9)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hphys) (Nat.mul_le_mul_left 17 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 component) (Nat.mul_le_mul_left 60 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 11 outside) (Nat.mul_le_mul_left 98 cutHi0)))))
      omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 200 h.he) (Nat.mul_le_mul_left 200 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h.hreserve1) (Nat.mul_le_mul_left 200 cap388)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf4) (Nat.mul_le_mul_left 180 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 132 h.hphys) (Nat.mul_le_mul_left 65 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 200 hqa) (Nat.mul_le_mul_left 10 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 93 surplus) (Nat.mul_le_mul_left 6 strong)))))
    omega
  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap388) (Nat.mul_le_mul_left 30 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) component)) (Nat.add_le_add (Nat.mul_le_mul_left 30 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 5 pbig)))))
    omega
/-- The component exclusion controls the shallow projection independently of deep reads. -/
theorem shallow_ge_389 (p : Program) (hv : ValidMatmul4x4 p) :
    389 ≤ Floor449Tiers.shallow p := by
  by_cases h : Floor449Tiers.shallow p ≤ 388
  · obtain ⟨freq,_,_,clean,counts⟩ := Floor449Census.program_counts p hv
    obtain ⟨base,small⟩ := ComponentSupply.program_budget p hv
    exfalso
    exact impossible counts h (by omega) (fun hs => by have b := small hs; omega)
  · omega

theorem cost_ge_450 (p : Program) (hv : ValidMatmul4x4 p) : 450 ≤ p.cost := by
  by_cases h : p.cost ≤ 449
  · have low := shallow_ge_389 p hv
    have high := Floor449Tiers.shallow_le p hv h
    omega
  · omega

#print axioms cost_ge_450
end Matmul4x4.Proofs.Component449
