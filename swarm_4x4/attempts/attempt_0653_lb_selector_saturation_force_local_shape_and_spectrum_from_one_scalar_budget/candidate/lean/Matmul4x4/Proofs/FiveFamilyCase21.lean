import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
theorem case21000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) large)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
    omega -splitDisjunctions

theorem case21001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 49
    · have branch1 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-50 := by omega -splitDisjunctions
      by_cases split : p ≤ 35
      · have branch2 : 0 ≤ -p+35 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 51
        · have branch3 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-52 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hv9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hca) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
      · have branch2 : 0 ≤ p-36 := by omega -splitDisjunctions
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            by_cases split : c ≤ -1
            · have branch5 : 0 ≤ -c-1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg branch5 zc)
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c := by omega -splitDisjunctions
              by_cases split : vertices ≤ 50
              · have branch6 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                apply excluded
                unfold FamilyInt
                apply Or.inl
                clear excluded
                exact ⟨by omega, by omega, by omega⟩
              · have branch6 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 50
          · have branch4 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-51 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch3 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 51
                  · have branch8 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                    apply excluded
                    unfold FamilyInt
                    apply Or.inr
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
                  · have branch8 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 41 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcap) (Int.add_nonneg hcopyR4 (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) hcc)))))
                    omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
  · have branch0 : 0 ≤ p-37 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 47
    · have branch1 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
      by_cases split : p ≤ 37
      · have branch2 : 0 ≤ -p+37 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ p-38 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 46
            · have branch5 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
              by_cases split : c ≤ 0
              · have branch6 : 0 ≤ -c := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-47 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) surplus))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg branch2 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-48 := by omega -splitDisjunctions
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ dd-122 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : p ≤ 37
            · have branch5 : 0 ≤ -p+37 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 48
              · have branch6 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 49
                · have branch7 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
                  by_cases split : c ≤ 1
                  · have branch8 : 0 ≤ -c+1 := by omega -splitDisjunctions
                    by_cases split : dd ≤ 122
                    · have branch9 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) surplus))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ dd-123 := by omega -splitDisjunctions
                      by_cases split : g ≤ 0
                      · have branch10 : 0 ≤ -g := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.add_nonneg branch4 hgl))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ g-1 := by omega -splitDisjunctions
                        by_cases split : t0 ≤ 191
                        · have branch11 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                          by_cases split : m4 ≤ 12
                          · have branch12 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ m4-13 := by omega -splitDisjunctions
                            by_cases split : m4 ≤ 13
                            · have branch13 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                              by_cases split : t0 ≤ 190
                              · have branch14 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ t0-191 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ m4-14 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch8))) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ t0-192 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9))) (Int.add_nonneg hv9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                          omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-2 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 123
                  · have branch8 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                    by_cases split : c ≤ 1
                    · have branch9 : 0 ≤ -c+1 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) surplus))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ c-2 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) surplus))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-124 := by omega -splitDisjunctions
                    by_cases split : g ≤ 1
                    · have branch9 : 0 ≤ -g+1 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 12
                      · have branch10 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg hl4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-13 := by omega -splitDisjunctions
                        by_cases split : n4 ≤ 26
                        · have branch11 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                          by_cases split : g ≤ 0
                          · have branch12 : 0 ≤ -g := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) branch11) (Int.add_nonneg hc4 hgl))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ g-1 := by omega -splitDisjunctions
                            by_cases split : n0 ≤ 43
                            · have branch13 : 0 ≤ -n0+43 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3))) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ n0-44 := by omega -splitDisjunctions
                              by_cases split : m4 ≤ 14
                              · have branch14 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                                by_cases split : c ≤ 1
                                · have branch15 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg branch15 (Int.add_nonneg branch11 hc4))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ c-2 := by omega -splitDisjunctions
                                  by_cases split : vertices ≤ 50
                                  · have branch16 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                                    apply excluded
                                    unfold FamilyInt
                                    apply Or.inr
                                    apply Or.inr
                                    apply Or.inl
                                    clear excluded
                                    exact ⟨by omega, by omega, by omega⟩
                                  · have branch16 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch16) (Int.add_nonneg branch13 branch11)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hv4)) (Int.add_nonneg (Int.add_nonneg hv9 hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hqov))))
                                    omega -splitDisjunctions
                              · have branch14 : 0 ≤ m4-15 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3))) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                        · have branch11 : 0 ≤ n4-27 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                    · have branch9 : 0 ≤ g-2 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg branch3 hgu))
                      omega -splitDisjunctions
            · have branch5 : 0 ≤ p-38 := by omega -splitDisjunctions
              by_cases split : dd ≤ 123
              · have branch6 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) surplus))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-124 := by omega -splitDisjunctions
                by_cases split : g ≤ 1
                · have branch7 : 0 ≤ -g+1 := by omega -splitDisjunctions
                  by_cases split : p ≤ 38
                  · have branch8 : 0 ≤ -p+38 := by omega -splitDisjunctions
                    by_cases split : c ≤ 1
                    · have branch9 : 0 ≤ -c+1 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg branch5 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ c-2 := by omega -splitDisjunctions
                      by_cases split : g ≤ 0
                      · have branch10 : 0 ≤ -g := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.add_nonneg branch9 hgl))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ g-1 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 48
                        · have branch11 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                          apply excluded
                          unfold FamilyInt
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                          omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-39 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) surplus))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ g-2 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch3 hgu))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          by_cases split : p ≤ 37
          · have branch4 : 0 ≤ -p+37 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hca) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-38 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions

theorem case21010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) large)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
    omega -splitDisjunctions

theorem case21011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 47
        · have branch3 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-48 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg hm9 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) hcd))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 48
      · have branch2 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-49 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 46
    · have branch1 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-47 := by omega -splitDisjunctions
      by_cases split : c ≤ 1
      · have branch2 : 0 ≤ -c+1 := by omega -splitDisjunctions
        by_cases split : dd ≤ 122
        · have branch3 : 0 ≤ -dd+122 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) surplus))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-123 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ c-2 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 71 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hvc9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) surplus)))))
          omega -splitDisjunctions

theorem case21100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) large)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
    omega -splitDisjunctions

theorem case21101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 47
        · have branch3 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-48 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg hm9 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) hcb))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 48
      · have branch2 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-49 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : p ≤ 38
    · have branch1 : 0 ≤ -p+38 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 46
        · have branch3 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-47 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ p-39 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
      omega -splitDisjunctions

theorem case21110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) large)))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
    omega -splitDisjunctions

theorem case21111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 47
        · have branch3 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-48 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg hm9 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) hcd))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 48
      · have branch2 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-49 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 46
    · have branch1 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-47 := by omega -splitDisjunctions
      by_cases split : c ≤ 1
      · have branch2 : 0 ≤ -c+1 := by omega -splitDisjunctions
        by_cases split : dd ≤ 122
        · have branch3 : 0 ≤ -dd+122 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) surplus))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-123 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ c-2 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 71 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hvc9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) surplus)))))
          omega -splitDisjunctions

end Matmul4x4.Proofs.FiveFamilyCounts
