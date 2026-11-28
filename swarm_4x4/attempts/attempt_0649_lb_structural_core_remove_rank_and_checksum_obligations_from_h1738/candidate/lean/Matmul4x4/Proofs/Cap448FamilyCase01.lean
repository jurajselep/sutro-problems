import Matmul4x4.Proofs.Cap448FamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
theorem case01000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case01001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 35
  · have branch0 : 0 ≤ -p+35 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 51
    · have branch1 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-52 := by omega -splitDisjunctions
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ dd-122 := by omega -splitDisjunctions
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega -splitDisjunctions
          by_cases split : d ≤ 2
          · have branch4 : 0 ≤ -d+2 := by omega -splitDisjunctions
            by_cases split : m4 ≤ 15
            · have branch5 : 0 ≤ -m4+15 := by omega -splitDisjunctions
              by_cases split : n4 ≤ 28
              · have branch6 : 0 ≤ -n4+28 := by omega -splitDisjunctions
                by_cases split : n1 ≤ 31
                · have branch7 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                  by_cases split : q1 ≤ 35
                  · have branch8 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) branch2)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ q1-36 := by omega -splitDisjunctions
                    by_cases split : p ≤ 34
                    · have branch9 : 0 ≤ -p+34 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg branch7 branch5)) (Int.add_nonneg branch4 (Int.add_nonneg branch2 hf4)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ p-35 := by omega -splitDisjunctions
                      by_cases split : c ≤ -1
                      · have branch10 : 0 ≤ -c-1 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg branch10 zc)
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ c := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 52
                        · have branch11 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                          apply excluded
                          unfold FamilyInt
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg branch11 branch7) (Int.add_nonneg branch5 (Int.add_nonneg branch4 hv4)))
                          omega -splitDisjunctions
                · have branch7 : 0 ≤ n1-32 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.add_nonneg branch5 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) hcc))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ n4-29 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg hreserve0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hv9)) (Int.add_nonneg hvc9 (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hca)))))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ m4-16 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg hf4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) hcc))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ d-3 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 52
          · have branch4 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-53 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : p ≤ 34
              · have branch6 : 0 ≤ -p+34 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-35 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
  · have branch0 : 0 ≤ p-36 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 49
    · have branch1 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 47
        · have branch3 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-48 := by omega -splitDisjunctions
          by_cases split : p ≤ 37
          · have branch4 : 0 ≤ -p+37 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : c ≤ 0
              · have branch6 : 0 ≤ -c := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c-1 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 48
                · have branch7 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ p-38 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-50 := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 50
        · have branch3 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            by_cases split : dd ≤ 121
            · have branch5 : 0 ≤ -dd+121 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-122 := by omega -splitDisjunctions
              by_cases split : c ≤ -1
              · have branch6 : 0 ≤ -c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg branch6 zc)
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c := by omega -splitDisjunctions
                apply excluded
                unfold FamilyInt
                apply Or.inr
                apply Or.inl
                clear excluded
                exact ⟨by omega, by omega, by omega⟩
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-51 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              by_cases split : c ≤ 0
              · have branch6 : 0 ≤ -c := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c-1 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch6 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 51
                  · have branch8 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                    apply excluded
                    unfold FamilyInt
                    apply Or.inr
                    apply Or.inr
                    apply Or.inr
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
                  · have branch8 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 51
            · have branch5 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-52 := by omega -splitDisjunctions
              by_cases split : c ≤ 2
              · have branch6 : 0 ≤ -c+2 := by omega -splitDisjunctions
                by_cases split : dd ≤ 123
                · have branch7 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-124 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch4 hgl))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 16
                    · have branch9 : 0 ≤ -m4+16 := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 52
                      · have branch10 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                        apply excluded
                        unfold FamilyInt
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inl
                        clear excluded
                        exact ⟨by omega, by omega, by omega⟩
                      · have branch10 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-17 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                      omega -splitDisjunctions
              · have branch6 : 0 ≤ c-3 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
        omega -splitDisjunctions

theorem case01010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case01011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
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
          by_cases split : p ≤ 34
          · have branch4 : 0 ≤ -p+34 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-35 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
      · have branch2 : 0 ≤ p-36 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            by_cases split : c ≤ -1
            · have branch5 : 0 ≤ -c-1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg branch5 zc)
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c := by omega -splitDisjunctions
              by_cases split : vertices ≤ 50
              · have branch6 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                apply excluded
                unfold FamilyInt
                apply Or.inr
                apply Or.inl
                clear excluded
                exact ⟨by omega, by omega, by omega⟩
              · have branch6 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg hvc9 hcd))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 50
            · have branch5 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-51 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
              omega -splitDisjunctions
  · have branch0 : 0 ≤ p-37 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : vertices ≤ 47
      · have branch2 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : p ≤ 37
      · have branch2 : 0 ≤ -p+37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 48
        · have branch3 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-49 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
      · have branch2 : 0 ≤ p-38 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
        omega -splitDisjunctions

theorem case01100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case01101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega -splitDisjunctions
    by_cases split : p ≤ 35
    · have branch1 : 0 ≤ -p+35 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 51
      · have branch2 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-52 := by omega -splitDisjunctions
        by_cases split : p ≤ 34
        · have branch3 : 0 ≤ -p+34 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-35 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ p-36 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 49
      · have branch2 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-50 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            by_cases split : c ≤ -1
            · have branch5 : 0 ≤ -c-1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg branch5 zc)
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c := by omega -splitDisjunctions
              by_cases split : vertices ≤ 50
              · have branch6 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                apply excluded
                unfold FamilyInt
                apply Or.inr
                apply Or.inl
                clear excluded
                exact ⟨by omega, by omega, by omega⟩
              · have branch6 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 hv9) (Int.add_nonneg hvc9 hcb))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 50
            · have branch5 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-51 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
              omega -splitDisjunctions
  · have branch0 : 0 ≤ p-37 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : vertices ≤ 47
      · have branch2 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : p ≤ 37
      · have branch2 : 0 ≤ -p+37 := by omega -splitDisjunctions
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 48
          · have branch4 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-49 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ c-2 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-38 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
        omega -splitDisjunctions

theorem case01110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case01111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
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
          by_cases split : p ≤ 34
          · have branch4 : 0 ≤ -p+34 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-35 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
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
                apply Or.inr
                apply Or.inl
                clear excluded
                exact ⟨by omega, by omega, by omega⟩
              · have branch6 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg hvc9 hcd))))
                omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 50
          · have branch4 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-51 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
  · have branch0 : 0 ≤ p-37 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : vertices ≤ 47
      · have branch2 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : p ≤ 37
      · have branch2 : 0 ≤ -p+37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 48
        · have branch3 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-49 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
      · have branch2 : 0 ≤ p-38 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
        omega -splitDisjunctions

end Matmul4x4.Proofs.Cap448FamilyCounts
