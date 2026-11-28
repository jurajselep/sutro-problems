import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
theorem case31000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : c ≤ 1
  · have branch0 : 0 ≤ -c+1 := by omega -splitDisjunctions
    by_cases split : p ≤ 39
    · have branch1 : 0 ≤ -p+39 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1) large))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 43
        · have branch3 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-44 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            by_cases split : g ≤ 0
            · have branch5 : 0 ≤ -g := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg branch2 hgl))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ g-1 := by omega -splitDisjunctions
              by_cases split : t0 ≤ 194
              · have branch6 : 0 ≤ -t0+194 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) outside)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ t0-195 := by omega -splitDisjunctions
                by_cases split : m4 ≤ 9
                · have branch7 : 0 ≤ -m4+9 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 195
                  · have branch8 : 0 ≤ -t0+195 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7)) (Int.add_nonneg branch5 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg outside (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) large))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-196 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ m4-10 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) outside)))))
                  omega -splitDisjunctions
    · have branch1 : 0 ≤ p-40 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ c-2 := by omega -splitDisjunctions
    by_cases split : p ≤ 41
    · have branch1 : 0 ≤ -p+41 := by omega -splitDisjunctions
      by_cases split : c ≤ 3
      · have branch2 : 0 ≤ -c+3 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 42
            · have branch5 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-43 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch0 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : p ≤ 40
                  · have branch8 : 0 ≤ -p+40 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 43
                    · have branch9 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-41 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            by_cases split : p ≤ 40
            · have branch5 : 0 ≤ -p+40 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-41 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ c-4 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-42 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
      omega -splitDisjunctions

theorem case31001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : c ≤ 0
  · have branch0 : 0 ≤ -c := by omega -splitDisjunctions
    by_cases split : p ≤ 36
    · have branch1 : 0 ≤ -p+36 := by omega -splitDisjunctions
      by_cases split : p ≤ 35
      · have branch2 : 0 ≤ -p+35 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ p-36 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) surplus))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ p-37 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 47
      · have branch2 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) surplus))))
        omega -splitDisjunctions
  · have branch0 : 0 ≤ c-1 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 48
    · have branch1 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-49 := by omega -splitDisjunctions
      by_cases split : c ≤ 1
      · have branch2 : 0 ≤ -c+1 := by omega -splitDisjunctions
        by_cases split : p ≤ 36
        · have branch3 : 0 ≤ -p+36 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 50
          · have branch4 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-51 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4)) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
              omega -splitDisjunctions
        · have branch3 : 0 ≤ p-37 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) surplus))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ c-2 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : p ≤ 36
            · have branch5 : 0 ≤ -p+36 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hca) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-37 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) surplus))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) surplus)))))
            omega -splitDisjunctions

theorem case31010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : c ≤ 1
  · have branch0 : 0 ≤ -c+1 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1) large))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 43
      · have branch2 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-44 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : g ≤ 0
          · have branch4 : 0 ≤ -g := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg branch1 hgl))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ g-1 := by omega -splitDisjunctions
            by_cases split : t0 ≤ 194
            · have branch5 : 0 ≤ -t0+194 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) outside)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ t0-195 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 9
              · have branch6 : 0 ≤ -m4+9 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 195
                · have branch7 : 0 ≤ -t0+195 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6)) (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg outside (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) large))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-10 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) outside)))))
                omega -splitDisjunctions
  · have branch0 : 0 ≤ c-2 := by omega -splitDisjunctions
    by_cases split : p ≤ 41
    · have branch1 : 0 ≤ -p+41 := by omega -splitDisjunctions
      by_cases split : c ≤ 3
      · have branch2 : 0 ≤ -c+3 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 42
            · have branch5 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-43 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch0 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : p ≤ 40
                  · have branch8 : 0 ≤ -p+40 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 43
                    · have branch9 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-41 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            by_cases split : p ≤ 40
            · have branch5 : 0 ≤ -p+40 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-41 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ c-4 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-42 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
      omega -splitDisjunctions

theorem case31011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : vertices ≤ 47
  · have branch0 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
    omega -splitDisjunctions
  · have branch0 : 0 ≤ vertices-48 := by omega -splitDisjunctions
    by_cases split : p ≤ 36
    · have branch1 : 0 ≤ -p+36 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ p-37 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega -splitDisjunctions

theorem case31100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : c ≤ 1
  · have branch0 : 0 ≤ -c+1 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1) large))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 43
      · have branch2 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-44 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : g ≤ 0
          · have branch4 : 0 ≤ -g := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg branch1 hgl))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ g-1 := by omega -splitDisjunctions
            by_cases split : t0 ≤ 194
            · have branch5 : 0 ≤ -t0+194 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) outside)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ t0-195 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 9
              · have branch6 : 0 ≤ -m4+9 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 195
                · have branch7 : 0 ≤ -t0+195 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6)) (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg outside (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) large))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-10 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) outside)))))
                omega -splitDisjunctions
  · have branch0 : 0 ≤ c-2 := by omega -splitDisjunctions
    by_cases split : p ≤ 41
    · have branch1 : 0 ≤ -p+41 := by omega -splitDisjunctions
      by_cases split : c ≤ 3
      · have branch2 : 0 ≤ -c+3 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 42
            · have branch5 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-43 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch0 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : p ≤ 40
                  · have branch8 : 0 ≤ -p+40 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 43
                    · have branch9 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-41 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            by_cases split : p ≤ 40
            · have branch5 : 0 ≤ -p+40 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-41 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ c-4 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-42 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
      omega -splitDisjunctions

theorem case31101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : vertices ≤ 47
  · have branch0 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
    omega -splitDisjunctions
  · have branch0 : 0 ≤ vertices-48 := by omega -splitDisjunctions
    by_cases split : p ≤ 36
    · have branch1 : 0 ≤ -p+36 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ p-37 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega -splitDisjunctions

theorem case31110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : c ≤ 1
  · have branch0 : 0 ≤ -c+1 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1) large))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 43
      · have branch2 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-44 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : g ≤ 0
          · have branch4 : 0 ≤ -g := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg branch1 hgl))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ g-1 := by omega -splitDisjunctions
            by_cases split : t0 ≤ 194
            · have branch5 : 0 ≤ -t0+194 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) outside)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ t0-195 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 9
              · have branch6 : 0 ≤ -m4+9 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 195
                · have branch7 : 0 ≤ -t0+195 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6)) (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg outside (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) large))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-196 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hr9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-10 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) outside)))))
                omega -splitDisjunctions
  · have branch0 : 0 ≤ c-2 := by omega -splitDisjunctions
    by_cases split : p ≤ 41
    · have branch1 : 0 ≤ -p+41 := by omega -splitDisjunctions
      by_cases split : c ≤ 3
      · have branch2 : 0 ≤ -c+3 := by omega -splitDisjunctions
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-40 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 42
            · have branch5 : 0 ≤ -vertices+42 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-43 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch0 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : p ≤ 40
                  · have branch8 : 0 ≤ -p+40 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 43
                    · have branch9 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-44 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-41 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            by_cases split : p ≤ 40
            · have branch5 : 0 ≤ -p+40 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-41 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ c-4 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-42 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 139 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcut3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 78 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) outside)))))
      omega -splitDisjunctions

theorem case31111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : vertices ≤ 47
  · have branch0 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
    omega -splitDisjunctions
  · have branch0 : 0 ≤ vertices-48 := by omega -splitDisjunctions
    by_cases split : p ≤ 36
    · have branch1 : 0 ≤ -p+36 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ p-37 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega -splitDisjunctions

end Matmul4x4.Proofs.FiveFamilyCounts
