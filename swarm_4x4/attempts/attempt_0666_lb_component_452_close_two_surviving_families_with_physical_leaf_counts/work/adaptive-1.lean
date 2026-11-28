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
  rcases h.alt4 with ⟨outside,large⟩|surplus
  · rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|hqa
    · by_cases cutL2 : c ≤ 2
      · by_cases cutL3 : vertices ≤ 43
        · by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 10 cutL4)))))
            omega
          · have cutH4 : 1 ≤ G := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 9 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) cutL2) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutL3) (Nat.mul_le_mul_left 9 cutH4)))))
            omega
        · have cutH3 : 44 ≤ vertices := by omega
          by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 10 cutL4)))))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : n₀ ≤ 45
            · by_cases cutL6 : q₁ ≤ 35
              · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutL6)))
                omega
              · have cutH6 : 36 ≤ q₁ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 outside) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH4) (Nat.mul_le_mul_left 2 cutH6)))))
                omega
            · have cutH5 : 46 ≤ n₀ := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 5 large))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.mul_le_mul_left 2 cutH5)))))
              omega
      · have cutH2 : 3 ≤ c := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 cap390) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.mul_le_mul_left 25 cutH2)))))
        omega
    · by_cases cutL2 : c ≤ 3
      · by_cases cutL3 : vertices ≤ 43
        · by_cases cutL4 : G ≤ 0
          · rcases h.alt1 with hp0|hp1
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutL4) (Nat.mul_le_mul_left 5 hp0)))))
              omega
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 5 large))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutL4) (Nat.mul_le_mul_left 2 hp1)))))
              omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : prod ≤ 40
            · by_cases cutL6 : n₄ ≤ 26
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hI) h.hl9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 cutL3) (Nat.mul_le_mul_left 5 cutH4)) (Nat.add_le_add cutL5 (Nat.mul_le_mul_left 4 cutL6)))))
                omega
              · have cutH6 : 27 ≤ n₄ := by omega
                by_cases cutL7 : n₀ ≤ 43
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 50 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 14 cutL3))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 cutH4) (Nat.mul_le_mul_left 28 cutL5)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH6) (Nat.mul_le_mul_left 20 cutL7)))))
                  omega
                · have cutH7 : 44 ≤ n₀ := by omega
                  by_cases cutL8 : m₄ ≤ 14
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 84 h.hspill) (Nat.mul_le_mul_left 84 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h.hreserve1) (Nat.mul_le_mul_left 84 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 180 h.hI) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hl9) (Nat.mul_le_mul_left 96 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 64 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 hqfinal) (Nat.mul_le_mul_left 80 cutL3)) (Nat.add_le_add (Nat.mul_le_mul_left 180 cutH4) (Nat.mul_le_mul_left 20 cutL8)))))
                    omega
                  · have cutH8 : 15 ≤ m₄ := by omega
                    by_cases awayL9 : prod ≤ 39
                    · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutL3 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH4) (Nat.mul_le_mul_left 2 awayL9))))
                      omega
                    · by_cases awayH9 : 41 ≤ prod
                      · have impossible := (Nat.add_le_add cutL5 awayH9)
                        omega
                      · have stop7 : prod ≤ 40 := by omega
                        have done7 : 40 ≤ prod := by omega
                        by_cases awayL10 : vertices ≤ 42
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 5 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hphys) (Nat.mul_le_mul_left 2 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 5 cutH4)) (Nat.add_le_add cutL5 (Nat.mul_le_mul_left 3 awayL10)))))
                          omega
                        · by_cases awayH10 : 44 ≤ vertices
                          · have impossible := (Nat.add_le_add cutL3 awayH10)
                            omega
                          · have stop14 : vertices ≤ 43 := by omega
                            have done14 : 43 ≤ vertices := by omega
                            by_cases awayL11 : c ≤ 1
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 5 done7) (Nat.mul_le_mul_left 3 awayL11)))))
                              omega
                            · by_cases awayH11 : 3 ≤ c
                              · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL5) (Nat.mul_le_mul_left 3 awayH11)))
                                omega
                              · have stop0 : c ≤ 2 := by omega
                                have done0 : 2 ≤ c := by omega
                                exact forbidden (Or.inr ⟨by omega,by omega,by omega⟩)
            · have cutH5 : 41 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0))) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutL2) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.mul_le_mul_left 5 cutH5)))))
              omega
        · have cutH3 : 44 ≤ vertices := by omega
          by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code)) (Nat.add_le_add (Nat.mul_le_mul_left 72 large) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH3) (Nat.mul_le_mul_left 160 cutL4)))))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : n₀ ≤ 45
            · by_cases cutL6 : c ≤ 1
              · by_cases cutL7 : prod ≤ 39
                · by_cases cutL8 : q₁ ≤ 35
                  · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutL8)))
                    omega
                  · have cutH8 : 36 ≤ q₁ := by omega
                    by_cases cutL9 : q₁ ≤ 36
                    · by_cases cutL10 : m₄ ≤ 15
                      · by_cases cutL11 : t₀ ≤ 194
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add code (Nat.mul_le_mul_left 42 large))) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutL10) (Nat.mul_le_mul_left 20 cutL11))))
                          omega
                        · have cutH11 : 195 ≤ t₀ := by omega
                          by_cases cutL12 : d ≤ 0
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 2 hqfinal)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutL5) (Nat.mul_le_mul_left 3 cutL6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 cutL7) (Nat.mul_le_mul_left 2 cutH8)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH11) (Nat.mul_le_mul_left 2 cutL12)))))
                            omega
                          · have cutH12 : 1 ≤ d := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 large) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutL9) (Nat.mul_le_mul_left 2 cutH12)))
                            omega
                      · have cutH10 : 16 ≤ m₄ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.hspill))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add outside (Nat.mul_le_mul_left 3 cutH4))) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutL6) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH8) (Nat.mul_le_mul_left 2 cutH10)))))
                        omega
                    · have cutH9 : 37 ≤ q₁ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.mul_le_mul_left 2 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add h.hl9 outside) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH4) (Nat.mul_le_mul_left 2 cutH9)))))
                      omega
                · have cutH7 : 40 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutL6) (Nat.mul_le_mul_left 72 cutH7)))))
                  omega
              · have cutH6 : 2 ≤ c := by omega
                by_cases cutL7 : prod ≤ 39
                · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH6) (Nat.mul_le_mul_left 4 cutL7)))
                  omega
                · have cutH7 : 40 ≤ prod := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 90 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.mul_le_mul_left 90 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hI) (Nat.mul_le_mul_left 15 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hv9) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.mul_le_mul_left 35 outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 108 cutH3)) (Nat.add_le_add (Nat.mul_le_mul_left 65 cutH4) (Nat.mul_le_mul_left 151 cutH7)))))
                  omega
            · have cutH5 : 46 ≤ n₀ := by omega
              by_cases cutL6 : n₀ ≤ 46
              · by_cases cutL7 : c ≤ 1
                · by_cases cutL8 : t₀ ≤ 195
                  · by_cases cutL9 : n₁ ≤ 30
                    · by_cases cutL10 : q₁ ≤ 35
                      · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutL10)))
                        omega
                      · have cutH10 : 36 ≤ q₁ := by omega
                        by_cases cutL11 : n₄ ≤ 27
                        · by_cases awayL12 : prod ≤ 38
                          · have impossible := (Nat.add_le_add large awayL12)
                            omega
                          · by_cases awayH12 : 40 ≤ prod
                            · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve0 (Nat.zero_le d)) (Nat.add_le_add cutH5 (Nat.add_le_add cutL8 (Nat.mul_le_mul_left 3 awayH12))))
                              omega
                            · have stop7 : prod ≤ 39 := by omega
                              have done7 : 39 ≤ prod := by omega
                              by_cases awayL13 : vertices ≤ 43
                              · have impossible := (Nat.add_le_add cutH3 awayL13)
                                omega
                              · by_cases awayH13 : 45 ≤ vertices
                                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hspill) (Nat.mul_le_mul_left 3 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hv9) outside))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 large) (Nat.add_le_add (Nat.mul_le_mul_left 3 hqfinal) cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH5) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH10) (Nat.mul_le_mul_left 3 awayH13)))))
                                  omega
                                · have stop14 : vertices ≤ 44 := by omega
                                  have done14 : 44 ≤ vertices := by omega
                                  by_cases awayL14 : c ≤ 0
                                  · have impossible := (Nat.add_le_add h.hc1 (Nat.add_le_add cutL9 awayL14))
                                    omega
                                  · by_cases awayH14 : 2 ≤ c
                                    · have impossible := (Nat.add_le_add cutL7 awayH14)
                                      omega
                                    · have stop0 : c ≤ 1 := by omega
                                      have done0 : 1 ≤ c := by omega
                                      exact forbidden (Or.inl ⟨by omega,by omega,by omega⟩)
                        · have cutH11 : 28 ≤ n₄ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hreserve0) (Nat.mul_le_mul_left 20 cap390))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 82 large) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutH3) (Nat.mul_le_mul_left 20 cutH4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH5) (Nat.mul_le_mul_left 20 cutL8)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH10) (Nat.mul_le_mul_left 20 cutH11)))))
                          omega
                    · have cutH9 : 31 ≤ n₁ := by omega
                      by_cases cutL10 : q₁ ≤ 35
                      · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutL10)))
                        omega
                      · have cutH10 : 36 ≤ q₁ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hspill) (Nat.mul_le_mul_left 6 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hI) (Nat.mul_le_mul_left 3 h.hl9)))) (Nat.add_le_add (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 8 large) (Nat.mul_le_mul_left 6 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutH9) (Nat.mul_le_mul_left 6 cutH10)))))
                        omega
                  · have cutH8 : 196 ≤ t₀ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.add_le_add h.hI h.hf9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hv9) (Nat.add_le_add outside (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.mul_le_mul_left 4 cutH8)))))
                    omega
                · have cutH7 : 2 ≤ c := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hspill) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve0) (Nat.mul_le_mul_left 4 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 8 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hv9) (Nat.mul_le_mul_left 8 (Nat.zero_le d))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 outside) (Nat.add_le_add (Nat.mul_le_mul_left 8 hqfinal) (Nat.mul_le_mul_left 8 cutH3))) (Nat.add_le_add (Nat.mul_le_mul_left 9 cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutH5) (Nat.mul_le_mul_left 19 cutH7)))))
                  omega
              · have cutH6 : 47 ≤ n₀ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hspill) (Nat.mul_le_mul_left 2 h.hreserve0)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 5 large))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.mul_le_mul_left 2 cutH6)))))
                omega
      · have cutH2 : 4 ≤ c := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hspill) (Nat.mul_le_mul_left 320 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hreserve0) (Nat.mul_le_mul_left 240 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 480 cap390) (Nat.mul_le_mul_left 169 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 416 h.hI) (Nat.mul_le_mul_left 80 h.hl9)) (Nat.add_le_add (Nat.mul_le_mul_left 256 h.hphys) (Nat.mul_le_mul_left 480 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 code) (Nat.mul_le_mul_left 260 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 160 hqov) (Nat.mul_le_mul_left 645 cutH2)))))
        omega
    · by_cases cutL2 : c ≤ 3
      · by_cases cutL3 : vertices ≤ 43
        · by_cases cutL4 : G ≤ 0
          · rcases h.alt1 with hp0|hp1
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 80 cutL4) (Nat.mul_le_mul_left 40 hp0)))))
              omega
            · by_cases cutL6 : m₄ ≤ 12
              · by_cases cutL7 : t₀ ≤ 196
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 large) (Nat.mul_le_mul_left 16 hp1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutL6) (Nat.mul_le_mul_left 20 cutL7))))
                  omega
                · have cutH7 : 197 ≤ t₀ := by omega
                  by_cases cutL8 : vertices ≤ 42
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.mul_le_mul_left 36 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 160 cutL4)) (Nat.add_le_add (Nat.mul_le_mul_left 36 hp1) (Nat.mul_le_mul_left 20 cutL8)))))
                    omega
                  · have cutH8 : 43 ≤ vertices := by omega
                    by_cases cutL9 : m₄ ≤ 11
                    · by_cases cutL10 : n₀ ≤ 48
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hgl) (Nat.mul_le_mul_left 27 h.hphys)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 code) (Nat.mul_le_mul_left 20 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqfinal) (Nat.mul_le_mul_left 80 cutL4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 hp1) (Nat.mul_le_mul_left 5 cutH8)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutL9) (Nat.mul_le_mul_left 20 cutL10)))))
                        omega
                      · have cutH10 : 49 ≤ n₀ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.mul_le_mul_left 8 cutL4)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.mul_le_mul_left 2 cutH10)))))
                        omega
                    · have cutH9 : 12 ≤ m₄ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.mul_le_mul_left 2 h.hreserve1))) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hgl) (Nat.mul_le_mul_left 3 h.hf9)))) (Nat.add_le_add (Nat.add_le_add h.hv9 (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.mul_le_mul_left 32 cutL4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 hp1) (Nat.mul_le_mul_left 4 cutH7)) (Nat.add_le_add cutH8 (Nat.mul_le_mul_left 4 cutH9)))))
                      omega
              · have cutH6 : 13 ≤ m₄ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 7 h.hgl)))) (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 5 large))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 28 cutL4)) (Nat.add_le_add (Nat.mul_le_mul_left 2 hp1) (Nat.mul_le_mul_left 2 cutH6)))))
                omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : prod ≤ 40
            · by_cases cutL6 : d ≤ 0
              · by_cases cutL7 : t₀ ≤ 195
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.mul_le_mul_left 20 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 70 h.hI) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 cutL3) (Nat.mul_le_mul_left 70 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL5) (Nat.mul_le_mul_left 20 cutL7)))))
                  omega
                · have cutH7 : 196 ≤ t₀ := by omega
                  by_cases cutL8 : m₄ ≤ 14
                  · by_cases cutL9 : prod ≤ 39
                    · have impossible := (Nat.add_le_add (Nat.add_le_add h.hgu (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add cutL3 (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH4) (Nat.mul_le_mul_left 2 cutL9))))
                      omega
                    · have cutH9 : 40 ≤ prod := by omega
                      by_cases cutL10 : n₄ ≤ 26
                      · by_cases cutL11 : n₁ ≤ 29
                        · by_cases cutL12 : t₀ ≤ 196
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 cutH4) (Nat.mul_le_mul_left 20 cutL8)) (Nat.add_le_add (Nat.mul_le_mul_left 10 cutH9) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutL10) (Nat.mul_le_mul_left 20 cutL12)))))
                            omega
                          · have cutH12 : 197 ≤ t₀ := by omega
                            by_cases cutL13 : n₀ ≤ 44
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add code (Nat.mul_le_mul_left 16 cutH4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 cutL5) (Nat.mul_le_mul_left 20 cutL6)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutL8) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutL10) (Nat.mul_le_mul_left 20 cutL13)))))
                              omega
                            · have cutH13 : 45 ≤ n₀ := by omega
                              by_cases awayL14 : prod ≤ 39
                              · have impossible := (Nat.add_le_add cutH9 awayL14)
                                omega
                              · by_cases awayH14 : 41 ≤ prod
                                · have impossible := (Nat.add_le_add cutL5 awayH14)
                                  omega
                                · have stop7 : prod ≤ 40 := by omega
                                  have done7 : 40 ≤ prod := by omega
                                  by_cases awayL15 : vertices ≤ 42
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add h.hc1 (Nat.add_le_add h.hI h.hphys)) (Nat.add_le_add (Nat.add_le_add cutH4 (Nat.mul_le_mul_left 2 cutL5)) (Nat.add_le_add cutL11 awayL15)))
                                    omega
                                  · by_cases awayH15 : 44 ≤ vertices
                                    · have impossible := (Nat.add_le_add cutL3 awayH15)
                                      omega
                                    · have stop14 : vertices ≤ 43 := by omega
                                      have done14 : 43 ≤ vertices := by omega
                                      by_cases awayL16 : c ≤ 1
                                      · have impossible := (Nat.add_le_add h.hc1 (Nat.add_le_add cutL11 awayL16))
                                        omega
                                      · by_cases awayH16 : 3 ≤ c
                                        · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL5) (Nat.mul_le_mul_left 3 awayH16)))
                                          omega
                                        · have stop0 : c ≤ 2 := by omega
                                          have done0 : 2 ≤ c := by omega
                                          exact forbidden (Or.inr ⟨by omega,by omega,by omega⟩)
                        · have cutH11 : 30 ≤ n₁ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hc4) (Nat.mul_le_mul_left 60 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hI) (Nat.mul_le_mul_left 48 h.hphys)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 (Nat.zero_le d)) (Nat.mul_le_mul_left 3 code)) (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 4 hqov))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 cutH4) (Nat.mul_le_mul_left 4 cutL8)) (Nat.add_le_add (Nat.mul_le_mul_left 120 cutH9) (Nat.mul_le_mul_left 60 cutH11)))))
                          omega
                      · have cutH10 : 27 ≤ n₄ := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 16 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.mul_le_mul_left 10 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf9) (Nat.mul_le_mul_left 16 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.mul_le_mul_left 20 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 32 cutH9) (Nat.mul_le_mul_left 20 cutH10)))))
                        omega
                  · have cutH8 : 15 ≤ m₄ := by omega
                    by_cases awayL9 : prod ≤ 39
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hI) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.mul_le_mul_left 2 cutL3))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH4) (Nat.mul_le_mul_left 2 cutH7)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH8) (Nat.mul_le_mul_left 5 awayL9)))))
                      omega
                    · by_cases awayH9 : 41 ≤ prod
                      · have impossible := (Nat.add_le_add cutL5 awayH9)
                        omega
                      · have stop7 : prod ≤ 40 := by omega
                        have done7 : 40 ≤ prod := by omega
                        by_cases awayL10 : vertices ≤ 42
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 7 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.hl9 (Nat.mul_le_mul_left 5 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 cutH4) (Nat.mul_le_mul_left 5 cutL5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH8) (Nat.mul_le_mul_left 5 awayL10)))))
                          omega
                        · by_cases awayH10 : 44 ≤ vertices
                          · have impossible := (Nat.add_le_add cutL3 awayH10)
                            omega
                          · have stop14 : vertices ≤ 43 := by omega
                            have done14 : 43 ≤ vertices := by omega
                            by_cases awayL11 : c ≤ 1
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc4) (Nat.mul_le_mul_left 2 h.he)) (Nat.add_le_add h.hreserve1 (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.mul_le_mul_left 2 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH7) (Nat.mul_le_mul_left 2 cutH8))) (Nat.add_le_add (Nat.mul_le_mul_left 3 done7) (Nat.add_le_add (Nat.mul_le_mul_left 2 done14) (Nat.mul_le_mul_left 4 awayL11)))))
                              omega
                            · by_cases awayH11 : 3 ≤ c
                              · have impossible := (Nat.add_le_add (Nat.add_le_add outside cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL5) (Nat.mul_le_mul_left 3 awayH11)))
                                omega
                              · have stop0 : c ≤ 2 := by omega
                                have done0 : 2 ≤ c := by omega
                                exact forbidden (Or.inr ⟨by omega,by omega,by omega⟩)
              · have cutH6 : 1 ≤ d := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hI) (Nat.mul_le_mul_left 40 h.hphys)) (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 cutL3) (Nat.mul_le_mul_left 40 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL5) (Nat.mul_le_mul_left 20 cutH6)))))
                omega
            · have cutH5 : 41 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.mul_le_mul_left 30 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.mul_le_mul_left 30 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.mul_le_mul_left 5 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 30 (Nat.zero_le d))) (Nat.add_le_add code (Nat.mul_le_mul_left 30 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 hqov) (Nat.mul_le_mul_left 19 cutL2)) (Nat.add_le_add (Nat.mul_le_mul_left 26 cutH4) (Nat.mul_le_mul_left 65 cutH5)))))
              omega
        · have cutH3 : 44 ≤ vertices := by omega
          by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add code (Nat.mul_le_mul_left 72 large))) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH3) (Nat.mul_le_mul_left 160 cutL4)))))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : t₀ ≤ 195
            · by_cases cutL6 : r₉ ≤ 34
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.mul_le_mul_left 6 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl9) outside)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 large) (Nat.mul_le_mul_left 7 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 6 cutL5) (Nat.mul_le_mul_left 6 cutL6))))
                omega
              · have cutH6 : 35 ≤ r₉ := by omega
                by_cases cutL7 : t₀ ≤ 194
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.mul_le_mul_left 60 h.hc4)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hI) (Nat.mul_le_mul_left 30 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 (Nat.zero_le d)) (Nat.mul_le_mul_left 3 code)) (Nat.add_le_add (Nat.mul_le_mul_left 50 outside) (Nat.mul_le_mul_left 76 large))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 48 cutH3)) (Nat.add_le_add (Nat.mul_le_mul_left 110 cutH4) (Nat.mul_le_mul_left 60 cutL7)))))
                  omega
                · have cutH7 : 195 ≤ t₀ := by omega
                  by_cases cutL8 : prod ≤ 39
                  · by_cases cutL9 : q₁ ≤ 35
                    · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutL9)))
                      omega
                    · have cutH9 : 36 ≤ q₁ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 60 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 cutH3) (Nat.mul_le_mul_left 40 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutH6) (Nat.mul_le_mul_left 60 cutH9)))))
                      omega
                  · have cutH8 : 40 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 60 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.mul_le_mul_left 60 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 108 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutH4) (Nat.mul_le_mul_left 56 cutH8)))))
                    omega
            · have cutH5 : 196 ≤ t₀ := by omega
              by_cases cutL6 : n₀ ≤ 48
              · by_cases cutL7 : q₁ ≤ 35
                · have impossible := (Nat.add_le_add (Nat.add_le_add h.hreserve1 (Nat.mul_le_mul_left 2 (Nat.zero_le d))) (Nat.add_le_add large (Nat.mul_le_mul_left 2 cutL7)))
                  omega
                · have cutH7 : 36 ≤ q₁ := by omega
                  by_cases cutL8 : t₀ ≤ 197
                  · by_cases cutL9 : n₀ ≤ 47
                    · by_cases cutL10 : c ≤ 1
                      · by_cases cutL11 : r₉ ≤ 34
                        · by_cases cutL12 : n₁ ≤ 30
                          · by_cases cutL13 : q₁ ≤ 36
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve1) (Nat.mul_le_mul_left 8 h.hv9)) (Nat.add_le_add outside (Nat.mul_le_mul_left 8 cutH3))) (Nat.add_le_add (Nat.add_le_add cutH4 (Nat.mul_le_mul_left 5 cutL10)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL11) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL12) (Nat.mul_le_mul_left 8 cutL13)))))
                              omega
                            · have cutH13 : 37 ≤ q₁ := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.mul_le_mul_left 60 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 code) (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.mul_le_mul_left 26 large))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 48 cutH3)) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutH4) (Nat.mul_le_mul_left 60 cutH13)))))
                              omega
                          · have cutH12 : 31 ≤ n₁ := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 60 h.hr9))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.add_le_add (Nat.mul_le_mul_left 106 large) (Nat.mul_le_mul_left 60 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 cutH3) (Nat.mul_le_mul_left 20 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutH7) (Nat.mul_le_mul_left 60 cutH12)))))
                            omega
                        · have cutH11 : 35 ≤ r₉ := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.mul_le_mul_left 60 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 outside) (Nat.add_le_add (Nat.mul_le_mul_left 26 large) (Nat.mul_le_mul_left 60 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 cutH3) (Nat.mul_le_mul_left 40 cutH4)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutH7) (Nat.mul_le_mul_left 60 cutH11)))))
                          omega
                      · have cutH10 : 2 ≤ c := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 20 h.hv9)))) (Nat.add_le_add (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 18 outside) (Nat.mul_le_mul_left 20 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 18 cutH4) (Nat.mul_le_mul_left 14 cutH10)))))
                        omega
                    · have cutH9 : 48 ≤ n₀ := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.he) (Nat.mul_le_mul_left 120 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 cap390) (Nat.mul_le_mul_left 60 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf9) (Nat.mul_le_mul_left 3 code)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 166 large)) (Nat.add_le_add (Nat.mul_le_mul_left 60 hqb) (Nat.mul_le_mul_left 48 cutH3))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 cutH4) (Nat.mul_le_mul_left 60 cutH7)) (Nat.add_le_add (Nat.mul_le_mul_left 60 cutL8) (Nat.mul_le_mul_left 60 cutH9)))))
                      omega
                  · have cutH8 : 198 ≤ t₀ := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add h.hI (Nat.add_le_add h.hf9 (Nat.mul_le_mul_left 3 h.hv9)))) (Nat.add_le_add (Nat.add_le_add outside (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 3 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.mul_le_mul_left 4 cutH8)))))
                    omega
              · have cutH6 : 49 ≤ n₀ := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.he) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve0) h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 cap390) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hI) (Nat.mul_le_mul_left 2 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 5 large) (Nat.mul_le_mul_left 2 hqb))) (Nat.add_le_add (Nat.mul_le_mul_left 2 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 2 cutH4) (Nat.mul_le_mul_left 2 cutH6)))))
                omega
      · have cutH2 : 4 ≤ c := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 480 h.hc1) (Nat.mul_le_mul_left 480 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 320 h.hr9) (Nat.mul_le_mul_left 480 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hreserve1) (Nat.mul_le_mul_left 480 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 169 h.hgl) (Nat.mul_le_mul_left 416 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hl9) (Nat.mul_le_mul_left 256 h.hphys)) (Nat.add_le_add (Nat.mul_le_mul_left 480 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 outside) (Nat.mul_le_mul_left 480 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 160 hqov) (Nat.mul_le_mul_left 645 cutH2)))))
        omega
    · by_cases cutL2 : prod ≤ 40
      · by_cases cutL3 : c ≤ 2
        · by_cases cutL4 : vertices ≤ 43
          · by_cases cutL5 : G ≤ 0
            · rcases h.alt1 with hp0|hp1
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hr9) (Nat.mul_le_mul_left 20 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hgl) (Nat.mul_le_mul_left 16 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 20 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add code (Nat.mul_le_mul_left 20 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 80 cutL5) (Nat.mul_le_mul_left 40 hp0)))))
                omega
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 160 cutL5) (Nat.mul_le_mul_left 36 hp1)))))
                omega
            · have cutH5 : 1 ≤ G := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 36 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.mul_le_mul_left 20 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL3) (Nat.mul_le_mul_left 36 cutH5)))))
              omega
          · have cutH4 : 44 ≤ vertices := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.he) (Nat.mul_le_mul_left 260 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 260 cap390) (Nat.mul_le_mul_left 40 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 160 outside))) (Nat.add_le_add (Nat.mul_le_mul_left 296 large) (Nat.add_le_add (Nat.mul_le_mul_left 260 hqa) (Nat.mul_le_mul_left 468 cutH4)))))
            omega
        · have cutH3 : 3 ≤ c := by omega
          have impossible := (Nat.add_le_add (Nat.add_le_add h.hgl (Nat.mul_le_mul_left 4 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 16 cutL2) (Nat.mul_le_mul_left 13 cutH3)))
          omega
      · have cutH2 : 41 ≤ prod := by omega
        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hc4) (Nat.mul_le_mul_left 260 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 260 h.hr9) (Nat.mul_le_mul_left 260 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hreserve1) (Nat.mul_le_mul_left 260 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h.hgl) (Nat.mul_le_mul_left 208 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 208 h.hphys) (Nat.mul_le_mul_left 260 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 code) (Nat.mul_le_mul_left 80 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 260 hqa) (Nat.mul_le_mul_left 200 cutH2)))))
        omega
  · rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|hqa
    · by_cases cutL2 : c ≤ 1
      · rcases psplit with ⟨psmall,codeStrong,strong⟩|pbig
        · by_cases cutL4 : prod ≤ 36
          · by_cases cutL5 : vertices ≤ 50
            · by_cases cutL6 : c ≤ 0
              · by_cases cutL7 : vertices ≤ 49
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL4) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 50 ≤ vertices := by omega
                  by_cases cutL8 : prod ≤ 35
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL5) (Nat.mul_le_mul_left 8 cutL8))))
                    omega
                  · have cutH8 : 36 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutL6) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.mul_le_mul_left 72 cutH8)))))
                    omega
              · have cutH6 : 1 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL4) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL5) (Nat.mul_le_mul_left 5 cutH6))))
                omega
            · have cutH5 : 51 ≤ vertices := by omega
              by_cases cutL6 : prod ≤ 35
              · by_cases cutL7 : vertices ≤ 51
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 52 ≤ vertices := by omega
                  by_cases cutL8 : prod ≤ 34
                  · by_cases cutL9 : vertices ≤ 53
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL9))))
                      omega
                    · have cutH9 : 54 ≤ vertices := by omega
                      by_cases cutL10 : prod ≤ 33
                      · by_cases cutL11 : vertices ≤ 55
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL10) (Nat.mul_le_mul_left 4 cutL11))))
                          omega
                        · have cutH11 : 56 ≤ vertices := by omega
                          rcases a2 with hca|hcb
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hc4) (Nat.mul_le_mul_left 164 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 82 h.hreserve1) (Nat.mul_le_mul_left 164 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le c)) (Nat.mul_le_mul_left 72 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 180 cutH11) (Nat.mul_le_mul_left 144 hca)))))
                            omega
                          · by_cases cutL13 : prod ≤ 32
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 2 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcb) (Nat.mul_le_mul_left 6 cutL13)))))
                              omega
                            · have cutH13 : 33 ≤ prod := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 20 cap390) (Nat.mul_le_mul_left 10 h.hf4)))) (Nat.add_le_add (Nat.add_le_add h.hm9 (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hv9) (Nat.mul_le_mul_left 9 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 surplus) (Nat.mul_le_mul_left 28 cutH11)) (Nat.add_le_add (Nat.mul_le_mul_left 10 hcb) (Nat.mul_le_mul_left 26 cutH13)))))
                              omega
                      · have cutH10 : 34 ≤ prod := by omega
                        rcases a3 with hcc|hcd
                        · by_cases cutL12 : c ≤ 0
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH9) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH10) (Nat.mul_le_mul_left 40 cutL12)))))
                            omega
                          · have cutH12 : 1 ≤ c := by omega
                            by_cases cutL13 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH12) (Nat.mul_le_mul_left 4 cutL13))))
                              omega
                            · have cutH13 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH10) (Nat.mul_le_mul_left 36 cutH13)))))
                              omega
                        · by_cases cutL12 : c ≤ 0
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH9) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH10) (Nat.mul_le_mul_left 40 cutL12)))))
                            omega
                          · have cutH12 : 1 ≤ c := by omega
                            by_cases cutL13 : vertices ≤ 54
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH12) (Nat.mul_le_mul_left 4 cutL13))))
                              omega
                            · have cutH13 : 55 ≤ vertices := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH10) (Nat.mul_le_mul_left 36 cutH13)))))
                              omega
                  · have cutH8 : 35 ≤ prod := by omega
                    rcases a3 with hcc|hcd
                    · by_cases cutL10 : c ≤ 0
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH8) (Nat.mul_le_mul_left 40 cutL10)))))
                        omega
                      · have cutH10 : 1 ≤ c := by omega
                        by_cases cutL11 : vertices ≤ 52
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH10) (Nat.mul_le_mul_left 4 cutL11))))
                          omega
                        · have cutH11 : 53 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH8) (Nat.mul_le_mul_left 36 cutH11)))))
                          omega
                    · by_cases cutL10 : c ≤ 0
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH8) (Nat.mul_le_mul_left 40 cutL10)))))
                        omega
                      · have cutH10 : 1 ≤ c := by omega
                        by_cases cutL11 : vertices ≤ 52
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH10) (Nat.mul_le_mul_left 4 cutL11))))
                          omega
                        · have cutH11 : 53 ≤ vertices := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH8) (Nat.mul_le_mul_left 36 cutH11)))))
                          omega
              · have cutH6 : 36 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH5) (Nat.mul_le_mul_left 72 cutH6)))))
                omega
          · have cutH4 : 37 ≤ prod := by omega
            by_cases cutL5 : vertices ≤ 48
            · by_cases cutL6 : prod ≤ 37
              · by_cases cutL7 : vertices ≤ 47
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 48 ≤ vertices := by omega
                  by_cases cutL8 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH4) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.mul_le_mul_left 40 cutL8)))))
                    omega
                  · have cutH8 : 1 ≤ c := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL5) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.mul_le_mul_left 5 cutH8))))
                    omega
              · have cutH6 : 38 ≤ prod := by omega
                by_cases cutL7 : vertices ≤ 45
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 46 ≤ vertices := by omega
                  by_cases cutL8 : c ≤ 0
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) codeStrong) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH6) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.mul_le_mul_left 40 cutL8)))))
                    omega
                  · have cutH8 : 1 ≤ c := by omega
                    by_cases cutL9 : vertices ≤ 46
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH8) (Nat.mul_le_mul_left 4 cutL9))))
                      omega
                    · have cutH9 : 47 ≤ vertices := by omega
                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH6) (Nat.mul_le_mul_left 36 cutH9)))))
                      omega
            · have cutH5 : 49 ≤ vertices := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH4) (Nat.mul_le_mul_left 36 cutH5)))))
              omega
        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutL2) (Nat.mul_le_mul_left 10 pbig)))))
          omega
      · have cutH2 : 2 ≤ c := by omega
        rcases psplit with ⟨psmall,codeStrong,strong⟩|pbig
        · by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutH2 (Nat.mul_le_mul_left 4 cutL4)))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : vertices ≤ 47
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutL5))))
              omega
            · have cutH5 : 48 ≤ vertices := by omega
              by_cases cutL6 : prod ≤ 37
              · by_cases cutL7 : vertices ≤ 49
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 50 ≤ vertices := by omega
                  by_cases cutL8 : prod ≤ 36
                  · rcases a3 with hcc|hcd
                    · by_cases cutL10 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL10))))
                        omega
                      · have cutH10 : 52 ≤ vertices := by omega
                        by_cases cutL11 : prod ≤ 35
                        · by_cases cutL12 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL11) (Nat.mul_le_mul_left 4 cutL12))))
                            omega
                          · have cutH12 : 54 ≤ vertices := by omega
                            by_cases cutL13 : prod ≤ 34
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 3 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 4 hcc) (Nat.mul_le_mul_left 10 cutL13)))))
                              omega
                            · have cutH13 : 35 ≤ prod := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH12) (Nat.mul_le_mul_left 8 cutH13)))))
                              omega
                        · have cutH11 : 36 ≤ prod := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH10) (Nat.mul_le_mul_left 8 cutH11)))))
                          omega
                    · by_cases cutL10 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL10))))
                        omega
                      · have cutH10 : 52 ≤ vertices := by omega
                        by_cases cutL11 : prod ≤ 35
                        · by_cases cutL12 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL11) (Nat.mul_le_mul_left 4 cutL12))))
                            omega
                          · have cutH12 : 54 ≤ vertices := by omega
                            by_cases cutL13 : prod ≤ 34
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 3 surplus))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcd) (Nat.mul_le_mul_left 6 cutL13)))))
                              omega
                            · have cutH13 : 35 ≤ prod := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 4 surplus))) (Nat.add_le_add (Nat.mul_le_mul_left 5 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 14 cutH12) (Nat.mul_le_mul_left 13 cutH13)))))
                              omega
                        · have cutH11 : 36 ≤ prod := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH10) (Nat.mul_le_mul_left 8 cutH11)))))
                          omega
                  · have cutH8 : 37 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH7) (Nat.mul_le_mul_left 8 cutH8)))))
                    omega
              · have cutH6 : 38 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH5) (Nat.mul_le_mul_left 8 cutH6)))))
                omega
        · by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutH2 (Nat.mul_le_mul_left 4 cutL4)))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : vertices ≤ 45
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 240 h.hspill) (Nat.mul_le_mul_left 240 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h.hreserve1) (Nat.mul_le_mul_left 240 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 160 h.hf9) (Nat.mul_le_mul_left 40 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 80 (Nat.zero_le d)) (Nat.mul_le_mul_left 8 code))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 surplus) (Nat.mul_le_mul_left 80 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 225 cutH2) (Nat.mul_le_mul_left 100 cutL5)))))
              omega
            · have cutH5 : 46 ≤ vertices := by omega
              by_cases cutL6 : c ≤ 2
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hspill) (Nat.mul_le_mul_left 60 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve1) (Nat.mul_le_mul_left 60 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hl9) (Nat.mul_le_mul_left 40 h.hv9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) (Nat.add_le_add (Nat.mul_le_mul_left 2 code) (Nat.mul_le_mul_left 5 surplus))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 hqov) (Nat.mul_le_mul_left 194 pbig)) (Nat.add_le_add (Nat.mul_le_mul_left 72 cutH5) (Nat.mul_le_mul_left 65 cutL6)))))
                omega
              · have cutH6 : 3 ≤ c := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 20 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 10 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 5 pbig) (Nat.mul_le_mul_left 30 cutH6)))))
                omega
    · by_cases cutL2 : c ≤ 1
      · by_cases cutL3 : G ≤ 0
        · rcases psplit with ⟨psmall,codeStrong,strong⟩|pbig
          · by_cases cutL5 : vertices ≤ 45
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutL5))))
              omega
            · have cutH5 : 46 ≤ vertices := by omega
              by_cases cutL6 : prod ≤ 37
              · by_cases cutL7 : vertices ≤ 47
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 48 ≤ vertices := by omega
                  by_cases cutL8 : prod ≤ 36
                  · by_cases cutL9 : vertices ≤ 49
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL9))))
                      omega
                    · have cutH9 : 50 ≤ vertices := by omega
                      by_cases cutL10 : prod ≤ 35
                      · by_cases cutL11 : vertices ≤ 51
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL10) (Nat.mul_le_mul_left 4 cutL11))))
                          omega
                        · have cutH11 : 52 ≤ vertices := by omega
                          by_cases cutL12 : prod ≤ 34
                          · rcases a3 with hcc|hcd
                            · by_cases cutL14 : vertices ≤ 53
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL12) (Nat.mul_le_mul_left 4 cutL14))))
                                omega
                              · have cutH14 : 54 ≤ vertices := by omega
                                by_cases cutL15 : prod ≤ 33
                                · by_cases cutL16 : vertices ≤ 55
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL15) (Nat.mul_le_mul_left 4 cutL16))))
                                    omega
                                  · have cutH16 : 56 ≤ vertices := by omega
                                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 164 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 82 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 164 cap390) (Nat.mul_le_mul_left 144 h.hv4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.add_le_add (Nat.mul_le_mul_left 32 (Nat.zero_le c)) (Nat.mul_le_mul_left 72 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 144 hcc) (Nat.mul_le_mul_left 180 cutH16)))))
                                    omega
                                · have cutH15 : 34 ≤ prod := by omega
                                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 160 cutL3))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH14) (Nat.mul_le_mul_left 72 cutH15)))))
                                  omega
                            · by_cases cutL14 : vertices ≤ 53
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL12) (Nat.mul_le_mul_left 4 cutL14))))
                                omega
                              · have cutH14 : 54 ≤ vertices := by omega
                                by_cases cutL15 : prod ≤ 33
                                · by_cases cutL16 : vertices ≤ 55
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c))) (Nat.add_le_add surplus (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL15) (Nat.mul_le_mul_left 4 cutL16))))
                                    omega
                                  · have cutH16 : 56 ≤ vertices := by omega
                                    by_cases cutL17 : prod ≤ 32
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcd) (Nat.mul_le_mul_left 6 cutL17)))))
                                      omega
                                    · have cutH17 : 33 ≤ prod := by omega
                                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 3 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hvc9) surplus)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 cutL3) (Nat.mul_le_mul_left 2 hcd)) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutH16) (Nat.mul_le_mul_left 10 cutH17)))))
                                      omega
                                · have cutH15 : 34 ≤ prod := by omega
                                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 160 cutL3))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH14) (Nat.mul_le_mul_left 72 cutH15)))))
                                  omega
                          · have cutH12 : 35 ≤ prod := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 160 cutL3))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH11) (Nat.mul_le_mul_left 72 cutH12)))))
                            omega
                      · have cutH10 : 36 ≤ prod := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 160 cutL3))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH9) (Nat.mul_le_mul_left 72 cutH10)))))
                        omega
                  · have cutH8 : 37 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 160 cutL3))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.mul_le_mul_left 72 cutH8)))))
                    omega
              · have cutH6 : 38 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 160 cutL3))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH5) (Nat.mul_le_mul_left 72 cutH6)))))
                omega
          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 5 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutL3) (Nat.mul_le_mul_left 10 pbig)))))
            omega
        · have cutH3 : 1 ≤ G := by omega
          by_cases cutL4 : prod ≤ 39
          · by_cases cutL5 : vertices ≤ 44
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL4) (Nat.mul_le_mul_left 4 cutL5))))
              omega
            · have cutH5 : 45 ≤ vertices := by omega
              rcases psplit with ⟨psmall,codeStrong,strong⟩|pbig
              · by_cases cutL7 : vertices ≤ 46
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 47 ≤ vertices := by omega
                  by_cases cutL8 : prod ≤ 37
                  · by_cases cutL9 : vertices ≤ 48
                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL9))))
                      omega
                    · have cutH9 : 49 ≤ vertices := by omega
                      by_cases cutL10 : prod ≤ 36
                      · by_cases cutL11 : vertices ≤ 50
                        · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL10) (Nat.mul_le_mul_left 4 cutL11))))
                          omega
                        · have cutH11 : 51 ≤ vertices := by omega
                          by_cases cutL12 : prod ≤ 35
                          · rcases a3 with hcc|hcd
                            · by_cases cutL14 : vertices ≤ 52
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL12) (Nat.mul_le_mul_left 4 cutL14))))
                                omega
                              · have cutH14 : 53 ≤ vertices := by omega
                                by_cases cutL15 : prod ≤ 34
                                · by_cases cutL16 : vertices ≤ 54
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL15) (Nat.mul_le_mul_left 4 cutL16))))
                                    omega
                                  · have cutH16 : 55 ≤ vertices := by omega
                                    by_cases cutL17 : prod ≤ 33
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 7 h.hgu)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 3 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 28 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 4 hcc) (Nat.mul_le_mul_left 10 cutL17)))))
                                      omega
                                    · have cutH17 : 34 ≤ prod := by omega
                                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH16) (Nat.mul_le_mul_left 72 cutH17)))))
                                      omega
                                · have cutH15 : 35 ≤ prod := by omega
                                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH14) (Nat.mul_le_mul_left 72 cutH15)))))
                                  omega
                            · by_cases cutL14 : vertices ≤ 52
                              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL12) (Nat.mul_le_mul_left 4 cutL14))))
                                omega
                              · have cutH14 : 53 ≤ vertices := by omega
                                by_cases cutL15 : prod ≤ 34
                                · by_cases cutL16 : vertices ≤ 54
                                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hgu) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 20 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL15) (Nat.mul_le_mul_left 4 cutL16))))
                                    omega
                                  · have cutH16 : 55 ≤ vertices := by omega
                                    by_cases cutL17 : prod ≤ 33
                                    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 cap390) (Nat.mul_le_mul_left 7 h.hgu)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 3 surplus))) (Nat.add_le_add (Nat.mul_le_mul_left 28 cutH3) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcd) (Nat.mul_le_mul_left 6 cutL17)))))
                                      omega
                                    · have cutH17 : 34 ≤ prod := by omega
                                      have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH16) (Nat.mul_le_mul_left 72 cutH17)))))
                                      omega
                                · have cutH15 : 35 ≤ prod := by omega
                                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH14) (Nat.mul_le_mul_left 72 cutH15)))))
                                  omega
                          · have cutH12 : 36 ≤ prod := by omega
                            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH11) (Nat.mul_le_mul_left 72 cutH12)))))
                            omega
                      · have cutH10 : 37 ≤ prod := by omega
                        have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH9) (Nat.mul_le_mul_left 72 cutH10)))))
                        omega
                  · have cutH8 : 38 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) (Nat.mul_le_mul_left 40 cutL2)) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH7) (Nat.mul_le_mul_left 72 cutH8)))))
                    omega
              · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutL2) (Nat.add_le_add (Nat.mul_le_mul_left 36 cutH5) (Nat.mul_le_mul_left 72 pbig)))))
                omega
          · have cutH4 : 40 ≤ prod := by omega
            have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutL2) (Nat.mul_le_mul_left 10 cutH4)))))
            omega
      · have cutH2 : 2 ≤ c := by omega
        rcases psplit with ⟨psmall,codeStrong,strong⟩|pbig
        · by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutH2 (Nat.mul_le_mul_left 4 cutL4)))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : vertices ≤ 47
            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 psmall) (Nat.mul_le_mul_left 4 cutL5))))
              omega
            · have cutH5 : 48 ≤ vertices := by omega
              by_cases cutL6 : prod ≤ 37
              · by_cases cutL7 : vertices ≤ 49
                · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL6) (Nat.mul_le_mul_left 4 cutL7))))
                  omega
                · have cutH7 : 50 ≤ vertices := by omega
                  by_cases cutL8 : prod ≤ 36
                  · rcases a3 with hcc|hcd
                    · by_cases cutL10 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL10))))
                        omega
                      · have cutH10 : 52 ≤ vertices := by omega
                        by_cases cutL11 : prod ≤ 35
                        · by_cases cutL12 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL11) (Nat.mul_le_mul_left 4 cutL12))))
                            omega
                          · have cutH12 : 54 ≤ vertices := by omega
                            by_cases cutL13 : prod ≤ 34
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.mul_le_mul_left 3 surplus)) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 4 hcc) (Nat.mul_le_mul_left 10 cutL13)))))
                              omega
                            · have cutH13 : 35 ≤ prod := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH12) (Nat.mul_le_mul_left 8 cutH13)))))
                              omega
                        · have cutH11 : 36 ≤ prod := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH10) (Nat.mul_le_mul_left 8 cutH11)))))
                          omega
                    · by_cases cutL10 : vertices ≤ 51
                      · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL8) (Nat.mul_le_mul_left 4 cutL10))))
                        omega
                      · have cutH10 : 52 ≤ vertices := by omega
                        by_cases cutL11 : prod ≤ 35
                        · by_cases cutL12 : vertices ≤ 53
                          · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL11) (Nat.mul_le_mul_left 4 cutL12))))
                            omega
                          · have cutH12 : 54 ≤ vertices := by omega
                            by_cases cutL13 : prod ≤ 34
                            · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 3 surplus))) (Nat.add_le_add (Nat.mul_le_mul_left 7 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 2 hcd) (Nat.mul_le_mul_left 6 cutL13)))))
                              omega
                            · have cutH13 : 35 ≤ prod := by omega
                              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hspill) (Nat.mul_le_mul_left 10 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 10 cap390) (Nat.mul_le_mul_left 6 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hv4) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hvc9) (Nat.mul_le_mul_left 4 surplus))) (Nat.add_le_add (Nat.mul_le_mul_left 5 hcd) (Nat.add_le_add (Nat.mul_le_mul_left 14 cutH12) (Nat.mul_le_mul_left 13 cutH13)))))
                              omega
                        · have cutH11 : 36 ≤ prod := by omega
                          have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH10) (Nat.mul_le_mul_left 8 cutH11)))))
                          omega
                  · have cutH8 : 37 ≤ prod := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH7) (Nat.mul_le_mul_left 8 cutH8)))))
                    omega
              · have cutH6 : 38 ≤ prod := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hphys) (Nat.mul_le_mul_left 8 surplus))) (Nat.add_le_add codeStrong (Nat.add_le_add (Nat.mul_le_mul_left 4 cutH5) (Nat.mul_le_mul_left 8 cutH6)))))
                omega
        · by_cases cutL4 : G ≤ 0
          · have impossible := (Nat.add_le_add h.hgl (Nat.add_le_add cutH2 (Nat.mul_le_mul_left 4 cutL4)))
            omega
          · have cutH4 : 1 ≤ G := by omega
            by_cases cutL5 : prod ≤ 39
            · by_cases cutL6 : vertices ≤ 46
              · by_cases cutL7 : c ≤ 2
                · by_cases cutL8 : vertices ≤ 45
                  · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 5 cutH2) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL5) (Nat.mul_le_mul_left 4 cutL8))))
                    omega
                  · have cutH8 : 46 ≤ vertices := by omega
                    have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hv9) code) (Nat.add_le_add (Nat.mul_le_mul_left 72 pbig) (Nat.add_le_add (Nat.mul_le_mul_left 40 cutL7) (Nat.mul_le_mul_left 36 cutH8)))))
                    omega
                · have cutH7 : 3 ≤ c := by omega
                  have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hphys) surplus) (Nat.add_le_add (Nat.mul_le_mul_left 8 cutL5) (Nat.add_le_add (Nat.mul_le_mul_left 4 cutL6) (Nat.mul_le_mul_left 5 cutH7))))
                  omega
              · have cutH6 : 47 ≤ vertices := by omega
                have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hspill) (Nat.mul_le_mul_left 30 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 30 cap390) (Nat.mul_le_mul_left 12 h.hf9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hv9) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 surplus) (Nat.mul_le_mul_left 10 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 53 pbig) (Nat.mul_le_mul_left 24 cutH6)))))
                omega
            · have cutH5 : 40 ≤ prod := by omega
              have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 40 h.hspill) (Nat.mul_le_mul_left 40 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve1) (Nat.mul_le_mul_left 40 cap390)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.mul_le_mul_left 10 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 20 (Nat.zero_le d)) code)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 surplus) (Nat.mul_le_mul_left 10 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 10 hqfinal) (Nat.mul_le_mul_left 50 cutH5)))))
              omega
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 hqb)))))
      omega
    · have impossible := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hc4) (Nat.mul_le_mul_left 20 h.he)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hreserve1) (Nat.mul_le_mul_left 20 cap390)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hf9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add code (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 hqa)))))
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
