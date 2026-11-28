import Matmul4x4.Proofs.Cap448FamilyCase01
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
theorem case11000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case11001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : p ≤ 35
    · have branch1 : 0 ≤ -p+35 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 51
      · have branch2 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-52 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            by_cases split : d ≤ 3
            · have branch5 : 0 ≤ -d+3 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 14
              · have branch6 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                by_cases split : n4 ≤ 28
                · have branch7 : 0 ≤ -n4+28 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 52
                  · have branch8 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                    by_cases split : n1 ≤ 31
                    · have branch9 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                      by_cases split : q1 ≤ 36
                      · have branch10 : 0 ≤ -q1+36 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) branch3)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ q1-37 := by omega -splitDisjunctions
                        by_cases split : p ≤ 34
                        · have branch11 : 0 ≤ -p+34 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) branch8) (Int.add_nonneg branch3 hphys))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ p-35 := by omega -splitDisjunctions
                          by_cases split : c ≤ -1
                          · have branch12 : 0 ≤ -c-1 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg branch12 zc)
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ c := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ n1-32 := by omega -splitDisjunctions
                      by_cases split : d ≤ 2
                      · have branch10 : 0 ≤ -d+2 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 32
                        · have branch11 : 0 ≤ -n1+32 := by omega -splitDisjunctions
                          by_cases split : q1 ≤ 35
                          · have branch12 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) branch3)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ q1-36 := by omega -splitDisjunctions
                            by_cases split : p ≤ 34
                            · have branch13 : 0 ≤ -p+34 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) branch8) (Int.add_nonneg branch3 hphys))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ p-35 := by omega -splitDisjunctions
                              by_cases split : c ≤ -1
                              · have branch14 : 0 ≤ -c-1 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg branch14 zc)
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ c := by omega -splitDisjunctions
                                apply excluded
                                unfold FamilyInt
                                apply Or.inl
                                clear excluded
                                exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ n1-33 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9) (Int.add_nonneg hphys (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ d-3 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                        omega -splitDisjunctions
                  · have branch8 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) branch5)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) hv4)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hv9) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hca)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ n4-29 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hca)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-15 := by omega -splitDisjunctions
                by_cases split : m4 ≤ 15
                · have branch7 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                  by_cases split : d ≤ 2
                  · have branch8 : 0 ≤ -d+2 := by omega -splitDisjunctions
                    by_cases split : n1 ≤ 31
                    · have branch9 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                      by_cases split : q1 ≤ 35
                      · have branch10 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) branch3)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ q1-36 := by omega -splitDisjunctions
                        by_cases split : p ≤ 34
                        · have branch11 : 0 ≤ -p+34 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg branch9 branch8)) (Int.add_nonneg branch7 (Int.add_nonneg branch3 hf4)))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ p-35 := by omega -splitDisjunctions
                          by_cases split : c ≤ -1
                          · have branch12 : 0 ≤ -c-1 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg branch12 zc)
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ c := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 52
                            · have branch13 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                              apply excluded
                              unfold FamilyInt
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg branch13 branch9) (Int.add_nonneg branch8 (Int.add_nonneg branch7 hv4)))
                              omega -splitDisjunctions
                    · have branch9 : 0 ≤ n1-32 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg hf4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) hcc))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ d-3 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill))) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ m4-16 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg hf9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) hca))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ d-4 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 52
            · have branch5 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-53 := by omega -splitDisjunctions
              by_cases split : c ≤ 1
              · have branch6 : 0 ≤ -c+1 := by omega -splitDisjunctions
                by_cases split : p ≤ 34
                · have branch7 : 0 ≤ -p+34 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ p-35 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 122
                  · have branch8 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) surplus))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-123 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                    omega -splitDisjunctions
              · have branch6 : 0 ≤ c-2 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
    · have branch1 : 0 ≤ p-36 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          by_cases split : p ≤ 36
          · have branch4 : 0 ≤ -p+36 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-37 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 47
            · have branch5 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-48 := by omega -splitDisjunctions
              by_cases split : dd ≤ 121
              · have branch6 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-122 := by omega -splitDisjunctions
                by_cases split : m4 ≤ 14
                · have branch7 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                  by_cases split : n4 ≤ 28
                  · have branch8 : 0 ≤ -n4+28 := by omega -splitDisjunctions
                    by_cases split : n0 ≤ 45
                    · have branch9 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6))) (Int.add_nonneg branch4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ n0-46 := by omega -splitDisjunctions
                      by_cases split : t0 ≤ 190
                      · have branch10 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                        by_cases split : n0 ≤ 46
                        · have branch11 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                          by_cases split : t0 ≤ 189
                          · have branch12 : 0 ≤ -t0+189 := by omega -splitDisjunctions
                            by_cases split : q1 ≤ 34
                            · have branch13 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch13) (Int.add_nonneg branch11 branch7)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) zd) hm4)))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ q1-35 := by omega -splitDisjunctions
                              by_cases split : c ≤ -1
                              · have branch14 : 0 ≤ -c-1 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg branch14 zc)
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ c := by omega -splitDisjunctions
                                by_cases split : vertices ≤ 48
                                · have branch15 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                                  apply excluded
                                  unfold FamilyInt
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inl
                                  clear excluded
                                  exact ⟨by omega, by omega, by omega⟩
                                · have branch15 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch15) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) branch9)) (Int.add_nonneg (Int.add_nonneg branch7 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hvc4)))
                                  omega -splitDisjunctions
                          · have branch12 : 0 ≤ t0-190 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) branch0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ n0-47 := by omega -splitDisjunctions
                          by_cases split : q1 ≤ 34
                          · have branch12 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) branch4) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ q1-35 := by omega -splitDisjunctions
                            by_cases split : c ≤ -1
                            · have branch13 : 0 ≤ -c-1 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg branch13 zc)
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ c := by omega -splitDisjunctions
                              by_cases split : vertices ≤ 48
                              · have branch14 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                                apply excluded
                                unfold FamilyInt
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inl
                                clear excluded
                                exact ⟨by omega, by omega, by omega⟩
                              · have branch14 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                omega -splitDisjunctions
                      · have branch10 : 0 ≤ t0-191 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6)) (Int.add_nonneg branch5 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                        omega -splitDisjunctions
                  · have branch8 : 0 ≤ n4-29 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 13
                    · have branch9 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                      by_cases split : n4 ≤ 29
                      · have branch10 : 0 ≤ -n4+29 := by omega -splitDisjunctions
                        by_cases split : n0 ≤ 46
                        · have branch11 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6))) (Int.add_nonneg branch4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl4 hl9))))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ n0-47 := by omega -splitDisjunctions
                          by_cases split : t0 ≤ 190
                          · have branch12 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                            by_cases split : q1 ≤ 34
                            · have branch13 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) branch4) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ q1-35 := by omega -splitDisjunctions
                              by_cases split : c ≤ -1
                              · have branch14 : 0 ≤ -c-1 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg branch14 zc)
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ c := by omega -splitDisjunctions
                                by_cases split : vertices ≤ 48
                                · have branch15 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                                  apply excluded
                                  unfold FamilyInt
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inr
                                  apply Or.inl
                                  clear excluded
                                  exact ⟨by omega, by omega, by omega⟩
                                · have branch15 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch15) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) branch11)) (Int.add_nonneg (Int.add_nonneg branch9 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hvc4)))
                                  omega -splitDisjunctions
                          · have branch12 : 0 ≤ t0-191 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6)) (Int.add_nonneg branch5 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                            omega -splitDisjunctions
                      · have branch10 : 0 ≤ n4-30 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg branch4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) hl4))))
                        omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-14 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9)))))
                      omega -splitDisjunctions
                · have branch7 : 0 ≤ m4-15 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg branch4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9)))))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            by_cases split : p ≤ 36
            · have branch5 : 0 ≤ -p+36 := by omega -splitDisjunctions
              by_cases split : c ≤ -1
              · have branch6 : 0 ≤ -c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg branch6 zc)
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c := by omega -splitDisjunctions
                by_cases split : vertices ≤ 50
                · have branch7 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                  apply excluded
                  unfold FamilyInt
                  apply Or.inr
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ p-37 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : p ≤ 36
        · have branch3 : 0 ≤ -p+36 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 50
          · have branch4 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-51 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch2 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 188
                  · have branch8 : 0 ≤ -t0+188 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 15
                    · have branch9 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 43
                      · have branch10 : 0 ≤ -n0+43 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-44 := by omega -splitDisjunctions
                        by_cases split : d ≤ 3
                        · have branch11 : 0 ≤ -d+3 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 51
                          · have branch12 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg branch11 branch9)) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1)) (Int.add_nonneg hreserve0 hvc4)))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ d-4 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 51
                          · have branch12 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
                            apply Or.inr
                            apply Or.inr
                            apply Or.inr
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-16 := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 51
                      · have branch10 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                        apply excluded
                        unfold FamilyInt
                        apply Or.inr
                        apply Or.inr
                        apply Or.inr
                        apply Or.inl
                        clear excluded
                        exact ⟨by omega, by omega, by omega⟩
                      · have branch10 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9)))))
                        omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-189 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 51
                    · have branch9 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inr
                      apply Or.inl
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                      omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 51
              · have branch6 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                by_cases split : c ≤ 2
                · have branch7 : 0 ≤ -c+2 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 123
                  · have branch8 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) surplus))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-124 := by omega -splitDisjunctions
                    by_cases split : g ≤ 0
                    · have branch9 : 0 ≤ -g := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg branch5 hgl))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ g-1 := by omega -splitDisjunctions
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
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                · have branch7 : 0 ≤ c-3 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ p-37 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 48
          · have branch4 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-49 := by omega -splitDisjunctions
            by_cases split : c ≤ 2
            · have branch5 : 0 ≤ -c+2 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 49
              · have branch6 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
                by_cases split : c ≤ 1
                · have branch7 : 0 ≤ -c+1 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 122
                  · have branch8 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-123 := by omega -splitDisjunctions
                    by_cases split : g ≤ 0
                    · have branch9 : 0 ≤ -g := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg branch2 hgl))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ g-1 := by omega -splitDisjunctions
                      by_cases split : d ≤ 1
                      · have branch10 : 0 ≤ -d+1 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 30
                        · have branch11 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                          by_cases split : q1 ≤ 35
                          · have branch12 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                            by_cases split : m4 ≤ 15
                            · have branch13 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                              by_cases split : t0 ≤ 189
                              · have branch14 : 0 ≤ -t0+189 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch13)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch8))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm4) hvc4))))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ t0-190 := by omega -splitDisjunctions
                                by_cases split : d ≤ 0
                                · have branch15 : 0 ≤ -d := by omega -splitDisjunctions
                                  by_cases split : q1 ≤ 34
                                  · have branch16 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch16) branch3) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ q1-35 := by omega -splitDisjunctions
                                    apply excluded
                                    unfold FamilyInt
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
                                · have branch15 : 0 ≤ d-1 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch15) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12)) (Int.add_nonneg branch3 hreserve1))
                                  omega -splitDisjunctions
                            · have branch13 : 0 ≤ m4-16 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9)))))
                              omega -splitDisjunctions
                          · have branch12 : 0 ≤ q1-36 := by omega -splitDisjunctions
                            apply excluded
                            unfold FamilyInt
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
                        · have branch11 : 0 ≤ n1-31 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ d-2 := by omega -splitDisjunctions
                        by_cases split : t0 ≤ 188
                        · have branch11 : 0 ≤ -t0+188 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg hl4 hl9))))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ t0-189 := by omega -splitDisjunctions
                          by_cases split : q1 ≤ 36
                          · have branch12 : 0 ≤ -q1+36 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10)) (Int.add_nonneg branch3 hreserve1))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ q1-37 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                · have branch7 : 0 ≤ c-2 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                by_cases split : dd ≤ 123
                · have branch7 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-124 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 15
                    · have branch9 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 13
                      · have branch10 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-14 := by omega -splitDisjunctions
                        by_cases split : t0 ≤ 190
                        · have branch11 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                          by_cases split : n1 ≤ 29
                          · have branch12 : 0 ≤ -n1+29 := by omega -splitDisjunctions
                            by_cases split : q1 ≤ 36
                            · have branch13 : 0 ≤ -q1+36 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) branch7)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ q1-37 := by omega -splitDisjunctions
                              by_cases split : n0 ≤ 42
                              · have branch14 : 0 ≤ -n0+42 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch5) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ n0-43 := by omega -splitDisjunctions
                                by_cases split : t0 ≤ 189
                                · have branch15 : 0 ≤ -t0+189 := by omega -splitDisjunctions
                                  by_cases split : q1 ≤ 37
                                  · have branch16 : 0 ≤ -q1+37 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch16) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch15)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm4) hvc4))))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ q1-38 := by omega -splitDisjunctions
                                    by_cases split : c ≤ 1
                                    · have branch17 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg branch17 (Int.add_nonneg branch12 hc1))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ c-2 := by omega -splitDisjunctions
                                      by_cases split : vertices ≤ 50
                                      · have branch18 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                        apply Or.inl
                                        clear excluded
                                        exact ⟨by omega, by omega, by omega⟩
                                      · have branch18 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch18) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch15) branch14)) (Int.add_nonneg (Int.add_nonneg branch9 (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hvc4)))
                                        omega -splitDisjunctions
                                · have branch15 : 0 ≤ t0-190 := by omega -splitDisjunctions
                                  by_cases split : q1 ≤ 37
                                  · have branch16 : 0 ≤ -q1+37 := by omega -splitDisjunctions
                                    by_cases split : c ≤ 1
                                    · have branch17 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg branch17 (Int.add_nonneg branch12 hc1))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ c-2 := by omega -splitDisjunctions
                                      by_cases split : vertices ≤ 50
                                      · have branch18 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                        apply Or.inl
                                        clear excluded
                                        exact ⟨by omega, by omega, by omega⟩
                                      · have branch18 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch18) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch16)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc4))))
                                        omega -splitDisjunctions
                                  · have branch16 : 0 ≤ q1-38 := by omega -splitDisjunctions
                                    by_cases split : n0 ≤ 43
                                    · have branch17 : 0 ≤ -n0+43 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch17) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch15)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) branch0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ n0-44 := by omega -splitDisjunctions
                                      by_cases split : c ≤ 1
                                      · have branch18 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                        have neg := (Int.add_nonneg branch18 (Int.add_nonneg branch12 hc1))
                                        omega -splitDisjunctions
                                      · have branch18 : 0 ≤ c-2 := by omega -splitDisjunctions
                                        by_cases split : vertices ≤ 50
                                        · have branch19 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                          apply Or.inl
                                          clear excluded
                                          exact ⟨by omega, by omega, by omega⟩
                                        · have branch19 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch19) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                          omega -splitDisjunctions
                          · have branch12 : 0 ≤ n1-30 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ t0-191 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7)) (Int.add_nonneg branch6 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                          omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-16 := by omega -splitDisjunctions
                      by_cases split : n4 ≤ 26
                      · have branch10 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ n4-27 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9)))))
                        omega -splitDisjunctions
            · have branch5 : 0 ≤ c-3 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch5 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : c ≤ 3
                · have branch7 : 0 ≤ -c+3 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 16
                  · have branch8 : 0 ≤ -m4+16 := by omega -splitDisjunctions
                    by_cases split : n4 ≤ 26
                    · have branch9 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9) (Int.add_nonneg branch8 hqov))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ n4-27 := by omega -splitDisjunctions
                      by_cases split : d ≤ 4
                      · have branch10 : 0 ≤ -d+4 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 28
                        · have branch11 : 0 ≤ -n1+28 := by omega -splitDisjunctions
                          by_cases split : m4 ≤ 15
                          · have branch12 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                            by_cases split : q1 ≤ 38
                            · have branch13 : 0 ≤ -q1+38 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) surplus)))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ q1-39 := by omega -splitDisjunctions
                              by_cases split : vertices ≤ 50
                              · have branch14 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                by_cases split : vertices ≤ 51
                                · have branch15 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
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
                                  apply Or.inl
                                  clear excluded
                                  exact ⟨by omega, by omega, by omega⟩
                                · have branch15 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg branch15 branch12) (Int.add_nonneg branch11 (Int.add_nonneg branch10 hv4)))
                                  omega -splitDisjunctions
                          · have branch12 : 0 ≤ m4-16 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg branch5 (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) surplus))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-29 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5)) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ d-5 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) branch5) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc) surplus))))
                        omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-17 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ c-4 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                  omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : g ≤ 0
    · have branch1 : 0 ≤ -g := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
      omega -splitDisjunctions
    · have branch1 : 0 ≤ g-1 := by omega -splitDisjunctions
      by_cases split : m4 ≤ 14
      · have branch2 : 0 ≤ -m4+14 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 47
          · have branch4 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 46
              · have branch6 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-48 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                by_cases split : c ≤ 1
                · have branch7 : 0 ≤ -c+1 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ c-2 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 48
                  · have branch8 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
                  · have branch8 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                    omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ m4-15 := by omega -splitDisjunctions
        by_cases split : m4 ≤ 15
        · have branch3 : 0 ≤ -m4+15 := by omega -splitDisjunctions
          by_cases split : g ≤ 1
          · have branch4 : 0 ≤ -g+1 := by omega -splitDisjunctions
            by_cases split : n0 ≤ 42
            · have branch5 : 0 ≤ -n0+42 := by omega -splitDisjunctions
              by_cases split : t0 ≤ 190
              · have branch6 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ t0-191 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ n0-43 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 46
              · have branch6 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                by_cases split : c ≤ 2
                · have branch7 : 0 ≤ -c+2 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 47
                  · have branch8 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
                    by_cases split : c ≤ 1
                    · have branch9 : 0 ≤ -c+1 := by omega -splitDisjunctions
                      by_cases split : dd ≤ 122
                      · have branch10 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ dd-123 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                    · have branch9 : 0 ≤ c-2 := by omega -splitDisjunctions
                      by_cases split : p ≤ 38
                      · have branch10 : 0 ≤ -p+38 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ p-39 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                  · have branch8 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                    by_cases split : dd ≤ 123
                    · have branch9 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ dd-124 := by omega -splitDisjunctions
                      by_cases split : p ≤ 38
                      · have branch10 : 0 ≤ -p+38 := by omega -splitDisjunctions
                        by_cases split : c ≤ 1
                        · have branch11 : 0 ≤ -c+1 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ c-2 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 48
                          · have branch12 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                      · have branch10 : 0 ≤ p-39 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                · have branch7 : 0 ≤ c-3 := by omega -splitDisjunctions
                  by_cases split : p ≤ 38
                  · have branch8 : 0 ≤ -p+38 := by omega -splitDisjunctions
                    by_cases split : c ≤ 3
                    · have branch9 : 0 ≤ -c+3 := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 48
                      · have branch10 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 49
                        · have branch11 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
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
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) branch5)) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 hv9) (Int.add_nonneg hvc9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
                    · have branch9 : 0 ≤ c-4 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9) (Int.add_nonneg branch5 branch3)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hf4)) (Int.add_nonneg (Int.add_nonneg hf9 hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-39 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg branch8 branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ g-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 124 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 31 by decide) hgu) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hca) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) surplus)))))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ m4-16 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 47
            · have branch5 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) zd))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-48 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 27 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions

theorem case11010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case11011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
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
          by_cases split : p ≤ 35
          · have branch4 : 0 ≤ -p+35 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 51
            · have branch5 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-52 := by omega -splitDisjunctions
              by_cases split : p ≤ 34
              · have branch6 : 0 ≤ -p+34 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-35 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ p-36 := by omega -splitDisjunctions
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
                by_cases split : vertices ≤ 50
                · have branch7 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                  apply excluded
                  unfold FamilyInt
                  apply Or.inr
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg hvc9 hcd))))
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
            by_cases split : n0 ≤ 45
            · have branch5 : 0 ≤ -n0+45 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 31 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hm9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9) hcd))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ n0-46 := by omega -splitDisjunctions
              by_cases split : c ≤ -1
              · have branch6 : 0 ≤ -c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg branch6 zc)
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c := by omega -splitDisjunctions
                by_cases split : vertices ≤ 48
                · have branch7 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                  apply excluded
                  unfold FamilyInt
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : c ≤ 1
      · have branch2 : 0 ≤ -c+1 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 48
        · have branch3 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-49 := by omega -splitDisjunctions
          by_cases split : p ≤ 36
          · have branch4 : 0 ≤ -p+36 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 50
            · have branch5 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-51 := by omega -splitDisjunctions
              by_cases split : p ≤ 35
              · have branch6 : 0 ≤ -p+35 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-36 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ p-37 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch1 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 189
                · have branch7 : 0 ≤ -t0+189 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hm9)) (Int.add_nonneg hvc9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcd)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-190 := by omega -splitDisjunctions
                  by_cases split : n0 ≤ 46
                  · have branch8 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg hc4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hvc4) (Int.add_nonneg hqfinal (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ n0-47 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 49
                    · have branch9 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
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
                    · have branch9 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg hvc9 hcd))))
                      omega -splitDisjunctions
      · have branch2 : 0 ≤ c-2 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          by_cases split : p ≤ 36
          · have branch4 : 0 ≤ -p+36 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-37 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 71 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) surplus)))))
            omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 46
      · have branch2 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-47 := by omega -splitDisjunctions
        by_cases split : dd ≤ 122
        · have branch3 : 0 ≤ -dd+122 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-123 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      by_cases split : p ≤ 38
      · have branch2 : 0 ≤ -p+38 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 47
        · have branch3 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-48 := by omega -splitDisjunctions
          by_cases split : dd ≤ 123
          · have branch4 : 0 ≤ -dd+123 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-124 := by omega -splitDisjunctions
            by_cases split : c ≤ 2
            · have branch5 : 0 ≤ -c+2 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch1 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : m4 ≤ 15
                · have branch7 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 48
                  · have branch8 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
                  · have branch8 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) surplus)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ m4-16 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-3 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ p-39 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
        omega -splitDisjunctions

theorem case11100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case11101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        by_cases split : p ≤ 35
        · have branch3 : 0 ≤ -p+35 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 51
          · have branch4 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-52 := by omega -splitDisjunctions
            by_cases split : p ≤ 34
            · have branch5 : 0 ≤ -p+34 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-35 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf9) hm9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) surplus)))))
              omega -splitDisjunctions
        · have branch3 : 0 ≤ p-36 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 49
          · have branch4 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-50 := by omega -splitDisjunctions
            by_cases split : dd ≤ 121
            · have branch5 : 0 ≤ -dd+121 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-122 := by omega -splitDisjunctions
              by_cases split : c ≤ 0
              · have branch6 : 0 ≤ -c := by omega -splitDisjunctions
                by_cases split : c ≤ -1
                · have branch7 : 0 ≤ -c-1 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg branch7 zc)
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ c := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 50
                  · have branch8 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                    apply excluded
                    unfold FamilyInt
                    apply Or.inr
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
                  · have branch8 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 hv9) (Int.add_nonneg hvc9 hcb))))
                    omega -splitDisjunctions
              · have branch6 : 0 ≤ c-1 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 50
                · have branch7 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) surplus))))
                  omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega -splitDisjunctions
          by_cases split : vertices ≤ 47
          · have branch4 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-48 := by omega -splitDisjunctions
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
                by_cases split : vertices ≤ 48
                · have branch7 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                  apply excluded
                  unfold FamilyInt
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inr
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 48
          · have branch4 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-49 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch3 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 49
                · have branch7 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
                  apply excluded
                  unfold FamilyInt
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
                · have branch7 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 hv9) (Int.add_nonneg hvc9 hcb))))
                  omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 49
      · have branch2 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-50 := by omega -splitDisjunctions
        by_cases split : p ≤ 36
        · have branch3 : 0 ≤ -p+36 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-37 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 71 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) surplus)))))
          omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 47
    · have branch1 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
      by_cases split : p ≤ 38
      · have branch2 : 0 ≤ -p+38 := by omega -splitDisjunctions
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 46
          · have branch4 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-47 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
              omega -splitDisjunctions
        · have branch3 : 0 ≤ c-2 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-39 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-48 := by omega -splitDisjunctions
      by_cases split : dd ≤ 123
      · have branch2 : 0 ≤ -dd+123 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ dd-124 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : g ≤ 1
          · have branch4 : 0 ≤ -g+1 := by omega -splitDisjunctions
            by_cases split : g ≤ 0
            · have branch5 : 0 ≤ -g := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ g-1 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 15
              · have branch6 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                by_cases split : p ≤ 38
                · have branch7 : 0 ≤ -p+38 := by omega -splitDisjunctions
                  by_cases split : c ≤ 1
                  · have branch8 : 0 ≤ -c+1 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-2 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 48
                    · have branch9 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                      apply Or.inl
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hv9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) surplus)))))
                      omega -splitDisjunctions
                · have branch7 : 0 ≤ p-39 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-16 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ g-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg branch3 hgu))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 71 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 48 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 27 by decide) surplus)))))
          omega -splitDisjunctions

theorem case11110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) large)))))
  omega -splitDisjunctions

theorem case11111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 38
  · have branch0 : 0 ≤ -p+38 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : p ≤ 37
      · have branch2 : 0 ≤ -p+37 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 48
        · have branch3 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            by_cases split : vertices ≤ 47
            · have branch5 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-48 := by omega -splitDisjunctions
              by_cases split : p ≤ 36
              · have branch6 : 0 ≤ -p+36 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-37 := by omega -splitDisjunctions
                by_cases split : dd ≤ 121
                · have branch7 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-122 := by omega -splitDisjunctions
                  by_cases split : c ≤ -1
                  · have branch8 : 0 ≤ -c-1 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg branch8 zc)
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ c := by omega -splitDisjunctions
                    apply excluded
                    unfold FamilyInt
                    apply Or.inr
                    apply Or.inr
                    apply Or.inr
                    apply Or.inr
                    apply Or.inr
                    apply Or.inr
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-49 := by omega -splitDisjunctions
          by_cases split : p ≤ 36
          · have branch4 : 0 ≤ -p+36 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 49
            · have branch5 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-50 := by omega -splitDisjunctions
              by_cases split : dd ≤ 121
              · have branch6 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-122 := by omega -splitDisjunctions
                by_cases split : c ≤ 0
                · have branch7 : 0 ≤ -c := by omega -splitDisjunctions
                  by_cases split : p ≤ 35
                  · have branch8 : 0 ≤ -p+35 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hm9 hcd))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-36 := by omega -splitDisjunctions
                    by_cases split : c ≤ -1
                    · have branch9 : 0 ≤ -c-1 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg branch9 zc)
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ c := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 50
                      · have branch10 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                        apply excluded
                        unfold FamilyInt
                        apply Or.inr
                        apply Or.inl
                        clear excluded
                        exact ⟨by omega, by omega, by omega⟩
                      · have branch10 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg hvc9 hcd))))
                        omega -splitDisjunctions
                · have branch7 : 0 ≤ c-1 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 50
                  · have branch8 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                    by_cases split : p ≤ 35
                    · have branch9 : 0 ≤ -p+35 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ p-36 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
                      omega -splitDisjunctions
          · have branch4 : 0 ≤ p-37 := by omega -splitDisjunctions
            by_cases split : c ≤ 0
            · have branch5 : 0 ≤ -c := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c-1 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch5 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 49
                  · have branch8 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
                    apply excluded
                    unfold FamilyInt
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
                  · have branch8 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg hvc9 hcd))))
                    omega -splitDisjunctions
      · have branch2 : 0 ≤ p-38 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 46
        · have branch3 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.add_nonneg branch2 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hphys) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-47 := by omega -splitDisjunctions
          by_cases split : dd ≤ 122
          · have branch4 : 0 ≤ -dd+122 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 45 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-123 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 47
      · have branch2 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-48 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : p ≤ 37
          · have branch4 : 0 ≤ -p+37 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 49
            · have branch5 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-50 := by omega -splitDisjunctions
              by_cases split : p ≤ 36
              · have branch6 : 0 ≤ -p+36 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-37 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ p-38 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch1 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : m4 ≤ 15
                · have branch7 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                  by_cases split : vertices ≤ 48
                  · have branch8 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                    apply Or.inl
                    clear excluded
                    exact ⟨by omega, by omega, by omega⟩
                  · have branch8 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) surplus)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ m4-16 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
  · have branch0 : 0 ≤ p-39 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
    omega -splitDisjunctions

end Matmul4x4.Proofs.Cap448FamilyCounts
