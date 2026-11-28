import Matmul4x4.Proofs.Cap448FamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
theorem case30000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 41
  · have branch0 : 0 ≤ -p+41 := by omega -splitDisjunctions
    by_cases split : c ≤ 3
    · have branch1 : 0 ≤ -c+3 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 41
          · have branch4 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-42 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : dd ≤ 121
              · have branch6 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              by_cases split : p ≤ 40
              · have branch6 : 0 ≤ -p+40 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 42
                · have branch7 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-43 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 122
                  · have branch8 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-123 := by omega -splitDisjunctions
                    by_cases split : g ≤ 0
                    · have branch9 : 0 ≤ -g := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg branch5 hgl))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ g-1 := by omega -splitDisjunctions
                      by_cases split : p ≤ 39
                      · have branch10 : 0 ≤ -p+39 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg branch10 hp0)
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ p-40 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 43
                        · have branch11 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                          apply excluded
                          unfold FamilyInt
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 44
                          · have branch12 : 0 ≤ -vertices+44 := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-45 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                            omega -splitDisjunctions
              · have branch6 : 0 ≤ p-41 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        by_cases split : p ≤ 40
        · have branch3 : 0 ≤ -p+40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-41 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 41
          · have branch4 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-42 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch2 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 196
                · have branch7 : 0 ≤ -t0+196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-197 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 10
                  · have branch8 : 0 ≤ -m4+10 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 197
                    · have branch9 : 0 ≤ -t0+197 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8)) (Int.add_nonneg branch6 branch5)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hI hl4)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-198 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6) branch4)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf4)) (Int.add_nonneg hv4 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-11 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
    · have branch1 : 0 ≤ c-4 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-42 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
    omega -splitDisjunctions

theorem case30001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega -splitDisjunctions

theorem case30010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 41
  · have branch0 : 0 ≤ -p+41 := by omega -splitDisjunctions
    by_cases split : c ≤ 3
    · have branch1 : 0 ≤ -c+3 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 42
        · have branch3 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 41
              · have branch6 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-42 := by omega -splitDisjunctions
                by_cases split : dd ≤ 121
                · have branch7 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              by_cases split : p ≤ 40
              · have branch6 : 0 ≤ -p+40 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-41 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-43 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : dd ≤ 121
            · have branch5 : 0 ≤ -dd+121 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-122 := by omega -splitDisjunctions
              by_cases split : c ≤ 1
              · have branch6 : 0 ≤ -c+1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c-2 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch6 hgl))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : p ≤ 39
                    · have branch9 : 0 ≤ -p+39 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg branch9 hp0)
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ p-40 := by omega -splitDisjunctions
                      by_cases split : p ≤ 40
                      · have branch10 : 0 ≤ -p+40 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 43
                        · have branch11 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                          apply excluded
                          unfold FamilyInt
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 44
                          · have branch12 : 0 ≤ -vertices+44 := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-45 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                            omega -splitDisjunctions
                      · have branch10 : 0 ≤ p-41 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        by_cases split : p ≤ 40
        · have branch3 : 0 ≤ -p+40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-41 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 41
          · have branch4 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-42 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch2 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 196
                · have branch7 : 0 ≤ -t0+196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-197 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 10
                  · have branch8 : 0 ≤ -m4+10 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 197
                    · have branch9 : 0 ≤ -t0+197 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8)) (Int.add_nonneg branch6 branch5)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hI hl4)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-198 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6) branch4)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf4)) (Int.add_nonneg hv4 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-11 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
    · have branch1 : 0 ≤ c-4 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-42 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
    omega -splitDisjunctions

theorem case30011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega -splitDisjunctions

theorem case30100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 41
  · have branch0 : 0 ≤ -p+41 := by omega -splitDisjunctions
    by_cases split : c ≤ 3
    · have branch1 : 0 ≤ -c+3 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 42
        · have branch3 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 41
              · have branch6 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-42 := by omega -splitDisjunctions
                by_cases split : dd ≤ 121
                · have branch7 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              by_cases split : p ≤ 40
              · have branch6 : 0 ≤ -p+40 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-41 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-43 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : dd ≤ 121
            · have branch5 : 0 ≤ -dd+121 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-122 := by omega -splitDisjunctions
              by_cases split : c ≤ 1
              · have branch6 : 0 ≤ -c+1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c-2 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch6 hgl))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : p ≤ 39
                    · have branch9 : 0 ≤ -p+39 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg branch9 hp0)
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ p-40 := by omega -splitDisjunctions
                      by_cases split : p ≤ 40
                      · have branch10 : 0 ≤ -p+40 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 43
                        · have branch11 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                          apply excluded
                          unfold FamilyInt
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 44
                          · have branch12 : 0 ≤ -vertices+44 := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-45 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                            omega -splitDisjunctions
                      · have branch10 : 0 ≤ p-41 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        by_cases split : p ≤ 40
        · have branch3 : 0 ≤ -p+40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-41 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 41
          · have branch4 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-42 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch2 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 196
                · have branch7 : 0 ≤ -t0+196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-197 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 10
                  · have branch8 : 0 ≤ -m4+10 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 197
                    · have branch9 : 0 ≤ -t0+197 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8)) (Int.add_nonneg branch6 branch5)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hI hl4)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-198 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6) branch4)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf4)) (Int.add_nonneg hv4 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-11 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
    · have branch1 : 0 ≤ c-4 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-42 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
    omega -splitDisjunctions

theorem case30101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega -splitDisjunctions

theorem case30110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 41
  · have branch0 : 0 ≤ -p+41 := by omega -splitDisjunctions
    by_cases split : c ≤ 3
    · have branch1 : 0 ≤ -c+3 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 42
        · have branch3 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
          by_cases split : p ≤ 40
          · have branch4 : 0 ≤ -p+40 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 41
              · have branch6 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
                by_cases split : c ≤ 0
                · have branch7 : 0 ≤ -c := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ c-1 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-42 := by omega -splitDisjunctions
                by_cases split : dd ≤ 121
                · have branch7 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                  by_cases split : c ≤ 0
                  · have branch8 : 0 ≤ -c := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-1 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ p-41 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-43 := by omega -splitDisjunctions
          by_cases split : dd ≤ 122
          · have branch4 : 0 ≤ -dd+122 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : dd ≤ 121
              · have branch6 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                by_cases split : c ≤ 0
                · have branch7 : 0 ≤ -c := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg hhall (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ c-1 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp0)))))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-123 := by omega -splitDisjunctions
            by_cases split : g ≤ 0
            · have branch5 : 0 ≤ -g := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg hl4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) hp0))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ g-1 := by omega -splitDisjunctions
              by_cases split : p ≤ 40
              · have branch6 : 0 ≤ -p+40 := by omega -splitDisjunctions
                by_cases split : p ≤ 39
                · have branch7 : 0 ≤ -p+39 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg branch7 hp0)
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ p-40 := by omega -splitDisjunctions
                  by_cases split : c ≤ 1
                  · have branch8 : 0 ≤ -c+1 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-2 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 43
                    · have branch9 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inl
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 44
                      · have branch10 : 0 ≤ -vertices+44 := by omega -splitDisjunctions
                        apply excluded
                        unfold FamilyInt
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        clear excluded
                        exact ⟨by omega, by omega, by omega⟩
                      · have branch10 : 0 ≤ vertices-45 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                        omega -splitDisjunctions
              · have branch6 : 0 ≤ p-41 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        by_cases split : p ≤ 40
        · have branch3 : 0 ≤ -p+40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-41 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 41
          · have branch4 : 0 ≤ -vertices+41 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-42 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch2 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 196
                · have branch7 : 0 ≤ -t0+196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-197 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 10
                  · have branch8 : 0 ≤ -m4+10 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 197
                    · have branch9 : 0 ≤ -t0+197 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8)) (Int.add_nonneg branch6 branch5)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hI hl4)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-198 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6) branch4)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf4)) (Int.add_nonneg hv4 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-11 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hr9) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
    · have branch1 : 0 ≤ c-4 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-42 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
    omega -splitDisjunctions

theorem case30111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega -splitDisjunctions

end Matmul4x4.Proofs.Cap448FamilyCounts
