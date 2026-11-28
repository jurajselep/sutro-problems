import Matmul4x4.Proofs.Cap448FamilyCase30
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
theorem case21000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) large)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 43
        · have branch3 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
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
              by_cases split : t0 ≤ 192
              · have branch6 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) outside)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ t0-193 := by omega -splitDisjunctions
                by_cases split : q1 ≤ 35
                · have branch7 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) large))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ q1-36 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) outside))))
                  omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    by_cases split : p ≤ 40
    · have branch1 : 0 ≤ -p+40 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-41 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
      omega -splitDisjunctions

theorem case21001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) (hcopyR9 : 0 ≤ 3*c+n0+t0+2*p+2*r9-2*dd-140) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : p ≤ 36
    · have branch1 : 0 ≤ -p+36 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 49
      · have branch2 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-50 := by omega -splitDisjunctions
        by_cases split : p ≤ 35
        · have branch3 : 0 ≤ -p+35 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 51
          · have branch4 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-52 := by omega -splitDisjunctions
            by_cases split : dd ≤ 121
            · have branch5 : 0 ≤ -dd+121 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-122 := by omega -splitDisjunctions
              by_cases split : c ≤ 0
              · have branch6 : 0 ≤ -c := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c-1 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 52
                · have branch7 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) branch6) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc) surplus))))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ p-36 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            by_cases split : c ≤ 0
            · have branch5 : 0 ≤ -c := by omega -splitDisjunctions
              by_cases split : dd ≤ 121
              · have branch6 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-122 := by omega -splitDisjunctions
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
                    by_cases split : vertices ≤ 51
                    · have branch9 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                      apply excluded
                      unfold FamilyInt
                      apply Or.inr
                      apply Or.inr
                      apply Or.inl
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcopyR4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)))))
                      omega -splitDisjunctions
            · have branch5 : 0 ≤ c-1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 50
              · have branch6 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch5 hgl))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 191
                    · have branch9 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                      by_cases split : n1 ≤ 32
                      · have branch10 : 0 ≤ -n1+32 := by omega -splitDisjunctions
                        by_cases split : m4 ≤ 12
                        · have branch11 : 0 ≤ -m4+12 := by omega -splitDisjunctions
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
                            by_cases split : vertices ≤ 52
                            · have branch13 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                              apply excluded
                              unfold FamilyInt
                              apply Or.inr
                              apply Or.inr
                              apply Or.inr
                              apply Or.inr
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcopyR4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ m4-13 := by omega -splitDisjunctions
                          by_cases split : m4 ≤ 14
                          · have branch12 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 51
                            · have branch13 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                              apply excluded
                              unfold FamilyInt
                              apply Or.inr
                              apply Or.inr
                              apply Or.inr
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                              by_cases split : vertices ≤ 52
                              · have branch14 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
                                apply excluded
                                unfold FamilyInt
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inl
                                clear excluded
                                exact ⟨by omega, by omega, by omega⟩
                              · have branch14 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcopyR4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)))))
                                omega -splitDisjunctions
                          · have branch12 : 0 ≤ m4-15 := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 51
                            · have branch13 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                              apply excluded
                              unfold FamilyInt
                              apply Or.inr
                              apply Or.inr
                              apply Or.inr
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                      · have branch10 : 0 ≤ n1-33 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 51
                        · have branch11 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                          apply excluded
                          unfold FamilyInt
                          apply Or.inr
                          apply Or.inr
                          apply Or.inr
                          apply Or.inl
                          clear excluded
                          exact ⟨by omega, by omega, by omega⟩
                        · have branch11 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-192 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 45
                      · have branch10 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-46 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 31
                        · have branch11 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                          by_cases split : n0 ≤ 46
                          · have branch12 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                            by_cases split : n1 ≤ 30
                            · have branch13 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                              by_cases split : vertices ≤ 51
                              · have branch14 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                                apply excluded
                                unfold FamilyInt
                                apply Or.inr
                                apply Or.inr
                                apply Or.inr
                                apply Or.inl
                                clear excluded
                                exact ⟨by omega, by omega, by omega⟩
                              · have branch14 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ n1-31 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                              omega -splitDisjunctions
                          · have branch12 : 0 ≤ n0-47 := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 51
                            · have branch13 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
                              apply excluded
                              unfold FamilyInt
                              apply Or.inr
                              apply Or.inr
                              apply Or.inr
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-32 := by omega -splitDisjunctions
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
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 51
            · have branch5 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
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
                    by_cases split : vertices ≤ 52
                    · have branch9 : 0 ≤ -vertices+52 := by omega -splitDisjunctions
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
                    · have branch9 : 0 ≤ vertices-53 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
                      omega -splitDisjunctions
              · have branch6 : 0 ≤ c-3 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
    · have branch1 : 0 ≤ p-37 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 47
      · have branch2 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-48 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            by_cases split : c ≤ 0
            · have branch5 : 0 ≤ -c := by omega -splitDisjunctions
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
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 48
              · have branch6 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 49
                · have branch7 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
                  by_cases split : c ≤ 1
                  · have branch8 : 0 ≤ -c+1 := by omega -splitDisjunctions
                    by_cases split : dd ≤ 122
                    · have branch9 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) surplus))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ dd-123 := by omega -splitDisjunctions
                      by_cases split : g ≤ 0
                      · have branch10 : 0 ≤ -g := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.add_nonneg branch5 hgl))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ g-1 := by omega -splitDisjunctions
                        by_cases split : t0 ≤ 191
                        · have branch11 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                          by_cases split : m4 ≤ 12
                          · have branch12 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ m4-13 := by omega -splitDisjunctions
                            by_cases split : m4 ≤ 14
                            · have branch13 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                              by_cases split : m4 ≤ 13
                              · have branch14 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                                by_cases split : q1 ≤ 35
                                · have branch15 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch15) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch14)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm4) hvc4))))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ q1-36 := by omega -splitDisjunctions
                                  by_cases split : n1 ≤ 30
                                  · have branch16 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                                    by_cases split : t0 ≤ 190
                                    · have branch17 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch17) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ t0-191 := by omega -splitDisjunctions
                                      by_cases split : q1 ≤ 37
                                      · have branch18 : 0 ≤ -q1+37 := by omega -splitDisjunctions
                                        by_cases split : n0 ≤ 45
                                        · have branch19 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                                          by_cases split : d ≤ 2
                                          · have branch20 : 0 ≤ -d+2 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch20) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch19) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) hl4)))
                                            omega -splitDisjunctions
                                          · have branch20 : 0 ≤ d-3 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch20) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch18)) (Int.add_nonneg branch1 hreserve1))
                                            omega -splitDisjunctions
                                        · have branch19 : 0 ≤ n0-46 := by omega -splitDisjunctions
                                          by_cases split : q1 ≤ 36
                                          · have branch20 : 0 ≤ -q1+36 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch20) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch16)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) branch9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                                            omega -splitDisjunctions
                                          · have branch20 : 0 ≤ q1-37 := by omega -splitDisjunctions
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
                                      · have branch18 : 0 ≤ q1-38 := by omega -splitDisjunctions
                                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch18) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                        omega -splitDisjunctions
                                  · have branch16 : 0 ≤ n1-31 := by omega -splitDisjunctions
                                    by_cases split : t0 ≤ 190
                                    · have branch17 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch17) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ t0-191 := by omega -splitDisjunctions
                                      by_cases split : n0 ≤ 46
                                      · have branch18 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                                        by_cases split : d ≤ 1
                                        · have branch19 : 0 ≤ -d+1 := by omega -splitDisjunctions
                                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch19) branch18) (Int.add_nonneg branch14 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) hvc4)))
                                          omega -splitDisjunctions
                                        · have branch19 : 0 ≤ d-2 := by omega -splitDisjunctions
                                          by_cases split : q1 ≤ 36
                                          · have branch20 : 0 ≤ -q1+36 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch20) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch19)) (Int.add_nonneg branch1 hreserve1))
                                            omega -splitDisjunctions
                                          · have branch20 : 0 ≤ q1-37 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch20) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch16) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                            omega -splitDisjunctions
                                      · have branch18 : 0 ≤ n0-47 := by omega -splitDisjunctions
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
                              · have branch14 : 0 ≤ m4-14 := by omega -splitDisjunctions
                                by_cases split : t0 ≤ 190
                                · have branch15 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                                  by_cases split : q1 ≤ 35
                                  · have branch16 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch16) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch15)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm4) hvc4))))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ q1-36 := by omega -splitDisjunctions
                                    by_cases split : t0 ≤ 189
                                    · have branch17 : 0 ≤ -t0+189 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch17) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ t0-190 := by omega -splitDisjunctions
                                      by_cases split : n0 ≤ 45
                                      · have branch18 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                                        by_cases split : d ≤ 1
                                        · have branch19 : 0 ≤ -d+1 := by omega -splitDisjunctions
                                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch19) branch18) (Int.add_nonneg branch13 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) hvc4)))
                                          omega -splitDisjunctions
                                        · have branch19 : 0 ≤ d-2 := by omega -splitDisjunctions
                                          by_cases split : q1 ≤ 36
                                          · have branch20 : 0 ≤ -q1+36 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch20) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch19)) (Int.add_nonneg branch1 hreserve1))
                                            omega -splitDisjunctions
                                          · have branch20 : 0 ≤ q1-37 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch20) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                            omega -splitDisjunctions
                                      · have branch18 : 0 ≤ n0-46 := by omega -splitDisjunctions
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
                                · have branch15 : 0 ≤ t0-191 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)))))
                                  omega -splitDisjunctions
                            · have branch13 : 0 ≤ m4-15 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch8))) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ t0-192 := by omega -splitDisjunctions
                          by_cases split : m4 ≤ 12
                          · have branch12 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                            by_cases split : m4 ≤ 11
                            · have branch13 : 0 ≤ -m4+11 := by omega -splitDisjunctions
                              by_cases split : t0 ≤ 192
                              · have branch14 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg branch8 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ t0-193 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9))) (Int.add_nonneg hv9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ m4-12 := by omega -splitDisjunctions
                              by_cases split : n1 ≤ 32
                              · have branch14 : 0 ≤ -n1+32 := by omega -splitDisjunctions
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
                              · have branch14 : 0 ≤ n1-33 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                omega -splitDisjunctions
                          · have branch12 : 0 ≤ m4-13 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)))))
                            omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-2 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 123
                  · have branch8 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                    by_cases split : c ≤ 1
                    · have branch9 : 0 ≤ -c+1 := by omega -splitDisjunctions
                      by_cases split : dd ≤ 122
                      · have branch10 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) surplus))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ dd-123 := by omega -splitDisjunctions
                        by_cases split : g ≤ 0
                        · have branch11 : 0 ≤ -g := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.add_nonneg branch5 hgl))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ g-1 := by omega -splitDisjunctions
                          by_cases split : n1 ≤ 30
                          · have branch12 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                            by_cases split : t0 ≤ 191
                            · have branch13 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                              by_cases split : m4 ≤ 12
                              · have branch14 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg (Int.add_nonneg branch9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ m4-13 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ t0-192 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                              omega -splitDisjunctions
                          · have branch12 : 0 ≤ n1-31 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                    · have branch9 : 0 ≤ c-2 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) surplus))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-124 := by omega -splitDisjunctions
                    by_cases split : g ≤ 1
                    · have branch9 : 0 ≤ -g+1 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 13
                      · have branch10 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                        by_cases split : n4 ≤ 27
                        · have branch11 : 0 ≤ -n4+27 := by omega -splitDisjunctions
                          by_cases split : n1 ≤ 29
                          · have branch12 : 0 ≤ -n1+29 := by omega -splitDisjunctions
                            by_cases split : g ≤ 0
                            · have branch13 : 0 ≤ -g := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) branch12) (Int.add_nonneg hc1 hgl))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ g-1 := by omega -splitDisjunctions
                              by_cases split : m4 ≤ 12
                              · have branch14 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                                by_cases split : q1 ≤ 39
                                · have branch15 : 0 ≤ -q1+39 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) branch8)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ q1-40 := by omega -splitDisjunctions
                                  by_cases split : c ≤ 1
                                  · have branch16 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg branch16 (Int.add_nonneg branch12 hc1))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ c-2 := by omega -splitDisjunctions
                                    by_cases split : vertices ≤ 50
                                    · have branch17 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                    · have branch17 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch17) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch14) branch12)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve0 (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hcopyR9 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                      omega -splitDisjunctions
                              · have branch14 : 0 ≤ m4-13 := by omega -splitDisjunctions
                                by_cases split : n4 ≤ 26
                                · have branch15 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch15) (Int.add_nonneg branch10 hqov))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ n4-27 := by omega -splitDisjunctions
                                  by_cases split : n0 ≤ 43
                                  · have branch16 : 0 ≤ -n0+43 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch16) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch15) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 37 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcopyR4) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqb)))))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ n0-44 := by omega -splitDisjunctions
                                    by_cases split : q1 ≤ 38
                                    · have branch17 : 0 ≤ -q1+38 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch17) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) branch8)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                                      omega -splitDisjunctions
                                    · have branch17 : 0 ≤ q1-39 := by omega -splitDisjunctions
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
                                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch19) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch16) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch15))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                          omega -splitDisjunctions
                          · have branch12 : 0 ≤ n1-30 := by omega -splitDisjunctions
                            by_cases split : m4 ≤ 12
                            · have branch13 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                              by_cases split : c ≤ 1
                              · have branch14 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ c-2 := by omega -splitDisjunctions
                                by_cases split : g ≤ 0
                                · have branch15 : 0 ≤ -g := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.add_nonneg branch14 hgl))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ g-1 := by omega -splitDisjunctions
                                  by_cases split : n1 ≤ 31
                                  · have branch16 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                                    by_cases split : vertices ≤ 50
                                    · have branch17 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                    · have branch17 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch17) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                      omega -splitDisjunctions
                                  · have branch16 : 0 ≤ n1-32 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch16) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                                    omega -splitDisjunctions
                            · have branch13 : 0 ≤ m4-13 := by omega -splitDisjunctions
                              by_cases split : n4 ≤ 26
                              · have branch14 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch14) (Int.add_nonneg branch10 hqov))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ n4-27 := by omega -splitDisjunctions
                                by_cases split : c ≤ 1
                                · have branch15 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch15) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ c-2 := by omega -splitDisjunctions
                                  by_cases split : g ≤ 0
                                  · have branch16 : 0 ≤ -g := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch16) (Int.add_nonneg branch15 hgl))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ g-1 := by omega -splitDisjunctions
                                    by_cases split : n1 ≤ 30
                                    · have branch17 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                                      by_cases split : n0 ≤ 44
                                      · have branch18 : 0 ≤ -n0+44 := by omega -splitDisjunctions
                                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch18) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                        omega -splitDisjunctions
                                      · have branch18 : 0 ≤ n0-45 := by omega -splitDisjunctions
                                        by_cases split : q1 ≤ 37
                                        · have branch19 : 0 ≤ -q1+37 := by omega -splitDisjunctions
                                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch19) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch17)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) branch8)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4))))
                                          omega -splitDisjunctions
                                        · have branch19 : 0 ≤ q1-38 := by omega -splitDisjunctions
                                          by_cases split : vertices ≤ 50
                                          · have branch20 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                          · have branch20 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch20) (Int.add_nonneg branch18 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14))) (Int.add_nonneg (Int.add_nonneg branch13 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 hv9) (Int.add_nonneg hvc9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                            omega -splitDisjunctions
                                    · have branch17 : 0 ≤ n1-31 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch17) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                      omega -splitDisjunctions
                        · have branch11 : 0 ≤ n4-28 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-14 := by omega -splitDisjunctions
                        by_cases split : m4 ≤ 15
                        · have branch11 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                          by_cases split : n1 ≤ 30
                          · have branch12 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                            by_cases split : t0 ≤ 191
                            · have branch13 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                              by_cases split : c ≤ 1
                              · have branch14 : 0 ≤ -c+1 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8))) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ c-2 := by omega -splitDisjunctions
                                by_cases split : g ≤ 0
                                · have branch15 : 0 ≤ -g := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.add_nonneg branch14 hgl))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ g-1 := by omega -splitDisjunctions
                                  by_cases split : vertices ≤ 50
                                  · have branch16 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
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
                                  · have branch16 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch16) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 27 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                                    omega -splitDisjunctions
                            · have branch13 : 0 ≤ t0-192 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hf9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov)))))
                              omega -splitDisjunctions
                          · have branch12 : 0 ≤ n1-31 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ m4-16 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3))) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                    · have branch9 : 0 ≤ g-2 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg branch3 hgu))
                      omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          by_cases split : g ≤ 0
          · have branch4 : 0 ≤ -g := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg branch3 hgl))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ g-1 := by omega -splitDisjunctions
            by_cases split : m4 ≤ 12
            · have branch5 : 0 ≤ -m4+12 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ m4-13 := by omega -splitDisjunctions
              by_cases split : n4 ≤ 26
              · have branch6 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 191
                · have branch7 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                  by_cases split : c ≤ 3
                  · have branch8 : 0 ≤ -c+3 := by omega -splitDisjunctions
                    by_cases split : d ≤ 5
                    · have branch9 : 0 ≤ -d+5 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 14
                      · have branch10 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 29
                        · have branch11 : 0 ≤ -n1+29 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 50
                          · have branch12 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 51
                            · have branch13 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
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
                            · have branch13 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg branch10 branch9)) (Int.add_nonneg (Int.add_nonneg branch7 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1)) (Int.add_nonneg hreserve0 hvc4)))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-30 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hca) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) surplus)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-15 := by omega -splitDisjunctions
                        by_cases split : n4 ≤ 25
                        · have branch11 : 0 ≤ -n4+25 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.add_nonneg branch3 branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) surplus))))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ n4-26 := by omega -splitDisjunctions
                          by_cases split : d ≤ 4
                          · have branch12 : 0 ≤ -d+4 := by omega -splitDisjunctions
                            by_cases split : m4 ≤ 15
                            · have branch13 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                              by_cases split : n1 ≤ 28
                              · have branch14 : 0 ≤ -n1+28 := by omega -splitDisjunctions
                                by_cases split : q1 ≤ 38
                                · have branch15 : 0 ≤ -q1+38 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) surplus)))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ q1-39 := by omega -splitDisjunctions
                                  by_cases split : vertices ≤ 50
                                  · have branch16 : 0 ≤ -vertices+50 := by omega -splitDisjunctions
                                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch16) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                                    omega -splitDisjunctions
                                  · have branch16 : 0 ≤ vertices-51 := by omega -splitDisjunctions
                                    by_cases split : vertices ≤ 51
                                    · have branch17 : 0 ≤ -vertices+51 := by omega -splitDisjunctions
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
                                    · have branch17 : 0 ≤ vertices-52 := by omega -splitDisjunctions
                                      have neg := (Int.add_nonneg (Int.add_nonneg branch17 branch14) (Int.add_nonneg branch13 (Int.add_nonneg branch12 hv4)))
                                      omega -splitDisjunctions
                              · have branch14 : 0 ≤ n1-29 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) surplus))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ m4-16 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) branch3)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) surplus))))
                              omega -splitDisjunctions
                          · have branch12 : 0 ≤ d-5 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg branch3 (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc) surplus))))
                            omega -splitDisjunctions
                    · have branch9 : 0 ≤ d-6 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 82 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 53 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hcopyR9) (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hca)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) surplus)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-4 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-192 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6)) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov) surplus))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ n4-27 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : g ≤ 0
    · have branch1 : 0 ≤ -g := by omega -splitDisjunctions
      by_cases split : vertices ≤ 45
      · have branch2 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-46 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : p ≤ 38
          · have branch4 : 0 ≤ -p+38 := by omega -splitDisjunctions
            by_cases split : c ≤ -1
            · have branch5 : 0 ≤ -c-1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg branch5 zc)
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c := by omega -splitDisjunctions
              by_cases split : c ≤ 0
              · have branch6 : 0 ≤ -c := by omega -splitDisjunctions
                by_cases split : vertices ≤ 46
                · have branch7 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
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
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg branch6 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) hgl))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ p-39 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ g-1 := by omega -splitDisjunctions
      by_cases split : m4 ≤ 12
      · have branch2 : 0 ≤ -m4+12 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 47
          · have branch4 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 46
              · have branch6 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
                by_cases split : p ≤ 38
                · have branch7 : 0 ≤ -p+38 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ p-39 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 192
                  · have branch8 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) branch5)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-193 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 11
                    · have branch9 : 0 ≤ -m4+11 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5))) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-12 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 46
                      · have branch10 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 30
                        · have branch11 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                          by_cases split : n0 ≤ 45
                          · have branch12 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal)))))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ n0-46 := by omega -splitDisjunctions
                            by_cases split : p ≤ 38
                            · have branch13 : 0 ≤ -p+38 := by omega -splitDisjunctions
                              by_cases split : c ≤ 0
                              · have branch14 : 0 ≤ -c := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg branch14 (Int.add_nonneg branch11 hc1))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ c-1 := by omega -splitDisjunctions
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
                                apply Or.inl
                                clear excluded
                                exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ p-39 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-31 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch5)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-47 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 31
                        · have branch11 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                          by_cases split : p ≤ 38
                          · have branch12 : 0 ≤ -p+38 := by omega -splitDisjunctions
                            by_cases split : c ≤ 0
                            · have branch13 : 0 ≤ -c := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)))))
                              omega -splitDisjunctions
                            · have branch13 : 0 ≤ c-1 := by omega -splitDisjunctions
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
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ p-39 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-32 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 45
                · have branch7 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 21 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-46 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
                  omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-48 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              by_cases split : c ≤ 1
              · have branch6 : 0 ≤ -c+1 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                  omega -splitDisjunctions
              · have branch6 : 0 ≤ c-2 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) surplus))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                by_cases split : c ≤ 1
                · have branch7 : 0 ≤ -c+1 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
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
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                    omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
                omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ m4-13 := by omega -splitDisjunctions
        by_cases split : c ≤ 3
        · have branch3 : 0 ≤ -c+3 := by omega -splitDisjunctions
          by_cases split : n4 ≤ 26
          · have branch4 : 0 ≤ -n4+26 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 47
            · have branch5 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                by_cases split : c ≤ 2
                · have branch7 : 0 ≤ -c+2 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov) surplus))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ c-3 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 192
                  · have branch8 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 14
                    · have branch9 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) surplus)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-15 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-193 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                    omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-48 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 48
              · have branch6 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                by_cases split : dd ≤ 123
                · have branch7 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc4) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-124 := by omega -splitDisjunctions
                  by_cases split : c ≤ 2
                  · have branch8 : 0 ≤ -c+2 := by omega -splitDisjunctions
                    by_cases split : p ≤ 38
                    · have branch9 : 0 ≤ -p+38 := by omega -splitDisjunctions
                      by_cases split : c ≤ 1
                      · have branch10 : 0 ≤ -c+1 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg branch10 (Int.add_nonneg branch4 hc4))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ c-2 := by omega -splitDisjunctions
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
                    · have branch9 : 0 ≤ p-39 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ c-3 := by omega -splitDisjunctions
                    by_cases split : p ≤ 38
                    · have branch9 : 0 ≤ -p+38 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch8)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ p-39 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) surplus))))
                      omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                by_cases split : c ≤ 2
                · have branch7 : 0 ≤ -c+2 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ c-3 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 15
                  · have branch8 : 0 ≤ -m4+15 := by omega -splitDisjunctions
                    by_cases split : n4 ≤ 25
                    · have branch9 : 0 ≤ -n4+25 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9) (Int.add_nonneg branch8 hqov))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ n4-26 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 43
                      · have branch10 : 0 ≤ -n0+43 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 28
                        · have branch11 : 0 ≤ -n1+28 := by omega -splitDisjunctions
                          by_cases split : n0 ≤ 42
                          · have branch12 : 0 ≤ -n0+42 := by omega -splitDisjunctions
                            by_cases split : t0 ≤ 191
                            · have branch13 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                              by_cases split : m4 ≤ 14
                              · have branch14 : 0 ≤ -m4+14 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) surplus)))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ m4-15 := by omega -splitDisjunctions
                                by_cases split : t0 ≤ 190
                                · have branch15 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) surplus)))
                                  omega -splitDisjunctions
                                · have branch15 : 0 ≤ t0-191 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) branch15) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) branch12))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 53 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
                                  omega -splitDisjunctions
                            · have branch13 : 0 ≤ t0-192 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                              omega -splitDisjunctions
                          · have branch12 : 0 ≤ n0-43 := by omega -splitDisjunctions
                            by_cases split : p ≤ 38
                            · have branch13 : 0 ≤ -p+38 := by omega -splitDisjunctions
                              by_cases split : vertices ≤ 49
                              · have branch14 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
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
                              · have branch14 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ p-39 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 27 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-29 := by omega -splitDisjunctions
                          by_cases split : t0 ≤ 191
                          · have branch12 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ t0-192 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) branch10))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
                            omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-44 := by omega -splitDisjunctions
                        by_cases split : p ≤ 38
                        · have branch11 : 0 ≤ -p+38 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 49
                          · have branch12 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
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
                          · have branch12 : 0 ≤ vertices-50 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.add_nonneg branch10 branch4)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hv4)) (Int.add_nonneg (Int.add_nonneg hv9 hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hqov))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ p-39 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch11) (Int.add_nonneg branch10 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6))) (Int.add_nonneg (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hv4)) (Int.add_nonneg (Int.add_nonneg hv9 hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hqov))))
                          omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-16 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ n4-27 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 46
            · have branch5 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
              by_cases split : p ≤ 38
              · have branch6 : 0 ≤ -p+38 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ p-39 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
                omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-47 := by omega -splitDisjunctions
              by_cases split : c ≤ 1
              · have branch6 : 0 ≤ -c+1 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgu) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 191
                  · have branch8 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 13
                    · have branch9 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg branch6 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-14 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-192 := by omega -splitDisjunctions
                    by_cases split : n0 ≤ 45
                    · have branch9 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ n0-46 := by omega -splitDisjunctions
                      by_cases split : n1 ≤ 30
                      · have branch10 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                        by_cases split : p ≤ 38
                        · have branch11 : 0 ≤ -p+38 := by omega -splitDisjunctions
                          by_cases split : c ≤ 0
                          · have branch12 : 0 ≤ -c := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg branch12 (Int.add_nonneg branch10 hc1))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ c-1 := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 47
                            · have branch13 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                              apply Or.inl
                              clear excluded
                              exact ⟨by omega, by omega, by omega⟩
                            · have branch13 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ p-39 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ n1-31 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch6))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                        omega -splitDisjunctions
              · have branch6 : 0 ≤ c-2 := by omega -splitDisjunctions
                by_cases split : vertices ≤ 48
                · have branch7 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
                  by_cases split : dd ≤ 123
                  · have branch8 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6) surplus))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ dd-124 := by omega -splitDisjunctions
                    by_cases split : p ≤ 38
                    · have branch9 : 0 ≤ -p+38 := by omega -splitDisjunctions
                      by_cases split : c ≤ 2
                      · have branch10 : 0 ≤ -c+2 := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 47
                        · have branch11 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg branch11 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg branch8 hphys))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ vertices-48 := by omega -splitDisjunctions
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
                      · have branch10 : 0 ≤ c-3 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                        omega -splitDisjunctions
                    · have branch9 : 0 ≤ p-39 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 21 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                      omega -splitDisjunctions
                · have branch7 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 21 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
                  omega -splitDisjunctions
        · have branch3 : 0 ≤ c-4 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
          omega -splitDisjunctions

theorem case21010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 43
      · have branch2 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) large)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-44 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) large)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : t0 ≤ 194
          · have branch4 : 0 ≤ -t0+194 := by omega -splitDisjunctions
            by_cases split : m4 ≤ 10
            · have branch5 : 0 ≤ -m4+10 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) large))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ m4-11 := by omega -splitDisjunctions
              by_cases split : t0 ≤ 192
              · have branch6 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.add_nonneg hl4 hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) large)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ t0-193 := by omega -splitDisjunctions
                by_cases split : q1 ≤ 35
                · have branch7 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) large))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ q1-36 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) large)))))
                  omega -splitDisjunctions
          · have branch4 : 0 ≤ t0-195 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3)) (Int.add_nonneg branch2 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9))) (Int.add_nonneg hv9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    by_cases split : p ≤ 40
    · have branch1 : 0 ≤ -p+40 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-41 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
      omega -splitDisjunctions

theorem case21011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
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
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-36 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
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
            by_cases split : n1 ≤ 32
            · have branch5 : 0 ≤ -n1+32 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 11
              · have branch6 : 0 ≤ -m4+11 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hf4)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcd)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-12 := by omega -splitDisjunctions
                by_cases split : n1 ≤ 31
                · have branch7 : 0 ≤ -n1+31 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 12
                  · have branch8 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcd)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-13 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 190
                    · have branch9 : 0 ≤ -t0+190 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 46
                      · have branch10 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 31 by decide) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) hm9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) hcd))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-47 := by omega -splitDisjunctions
                        by_cases split : q1 ≤ 34
                        · have branch11 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) branch2) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ q1-35 := by omega -splitDisjunctions
                          by_cases split : c ≤ -1
                          · have branch12 : 0 ≤ -c-1 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg branch12 zc)
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ c := by omega -splitDisjunctions
                            by_cases split : vertices ≤ 48
                            · have branch13 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                            · have branch13 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 21 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-191 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)))))
                      omega -splitDisjunctions
                · have branch7 : 0 ≤ n1-32 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 191
                  · have branch8 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                    by_cases split : q1 ≤ 34
                    · have branch9 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) branch2) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ q1-35 := by omega -splitDisjunctions
                      by_cases split : c ≤ -1
                      · have branch10 : 0 ≤ -c-1 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg branch10 zc)
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ c := by omega -splitDisjunctions
                        by_cases split : vertices ≤ 48
                        · have branch11 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                        · have branch11 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc4) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hcd))))
                          omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-192 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4))) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9) (Int.add_nonneg hv9 (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)))))
                    omega -splitDisjunctions
            · have branch5 : 0 ≤ n1-33 := by omega -splitDisjunctions
              by_cases split : n0 ≤ 48
              · have branch6 : 0 ≤ -n0+48 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 23 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) hm9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) hcd))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ n0-49 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 192
                · have branch7 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                  by_cases split : q1 ≤ 34
                  · have branch8 : 0 ≤ -q1+34 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) branch2) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ q1-35 := by omega -splitDisjunctions
                    by_cases split : c ≤ -1
                    · have branch9 : 0 ≤ -c-1 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg branch9 zc)
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ c := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 48
                      · have branch10 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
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
                      · have branch10 : 0 ≤ vertices-49 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 21 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                        omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-193 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4)) (Int.add_nonneg branch3 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9))) (Int.add_nonneg hv9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
                  omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 48
      · have branch2 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-49 := by omega -splitDisjunctions
        by_cases split : p ≤ 36
        · have branch3 : 0 ≤ -p+36 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-37 := by omega -splitDisjunctions
          by_cases split : dd ≤ 122
          · have branch4 : 0 ≤ -dd+122 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-123 := by omega -splitDisjunctions
            by_cases split : c ≤ 1
            · have branch5 : 0 ≤ -c+1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hf4)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c-2 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega -splitDisjunctions
      by_cases split : vertices ≤ 45
      · have branch2 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-46 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : p ≤ 38
          · have branch4 : 0 ≤ -p+38 := by omega -splitDisjunctions
            by_cases split : c ≤ -1
            · have branch5 : 0 ≤ -c-1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg branch5 zc)
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c := by omega -splitDisjunctions
              by_cases split : vertices ≤ 46
              · have branch6 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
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
                apply Or.inl
                clear excluded
                exact ⟨by omega, by omega, by omega⟩
              · have branch6 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ p-39 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-1 := by omega -splitDisjunctions
      by_cases split : p ≤ 39
      · have branch2 : 0 ≤ -p+39 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            by_cases split : p ≤ 38
            · have branch5 : 0 ≤ -p+38 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 46
              · have branch6 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch1 hgl))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 192
                    · have branch9 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 12
                      · have branch10 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-13 := by omega -splitDisjunctions
                        by_cases split : t0 ≤ 191
                        · have branch11 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                          by_cases split : m4 ≤ 13
                          · have branch12 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg branch4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ m4-14 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ t0-192 := by omega -splitDisjunctions
                          by_cases split : n0 ≤ 45
                          · have branch12 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg branch5 (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ n0-46 := by omega -splitDisjunctions
                            by_cases split : n1 ≤ 30
                            · have branch13 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                              by_cases split : vertices ≤ 47
                              · have branch14 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                                apply Or.inl
                                clear excluded
                                exact ⟨by omega, by omega, by omega⟩
                              · have branch14 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                            · have branch13 : 0 ≤ n1-31 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-193 := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 47
                      · have branch10 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                        apply Or.inl
                        clear excluded
                        exact ⟨by omega, by omega, by omega⟩
                      · have branch10 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
            · have branch5 : 0 ≤ p-39 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
              omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            by_cases split : p ≤ 38
            · have branch5 : 0 ≤ -p+38 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 47
              · have branch6 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-48 := by omega -splitDisjunctions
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
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
                      omega -splitDisjunctions
            · have branch5 : 0 ≤ p-39 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 45
              · have branch6 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-46 := by omega -splitDisjunctions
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
                    by_cases split : m4 ≤ 12
                    · have branch9 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-13 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 13
                      · have branch10 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                        by_cases split : n4 ≤ 26
                        · have branch11 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch11) (Int.add_nonneg branch10 hqov))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ n4-27 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7)) (Int.add_nonneg branch5 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-14 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                        omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-40 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
        omega -splitDisjunctions

theorem case21100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 39
  · have branch0 : 0 ≤ -p+39 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 43
      · have branch2 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) large)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-44 := by omega -splitDisjunctions
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) large)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-122 := by omega -splitDisjunctions
          by_cases split : t0 ≤ 194
          · have branch4 : 0 ≤ -t0+194 := by omega -splitDisjunctions
            by_cases split : m4 ≤ 10
            · have branch5 : 0 ≤ -m4+10 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) large))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ m4-11 := by omega -splitDisjunctions
              by_cases split : t0 ≤ 192
              · have branch6 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd))) (Int.add_nonneg (Int.add_nonneg hl4 hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) large)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ t0-193 := by omega -splitDisjunctions
                by_cases split : q1 ≤ 35
                · have branch7 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) large))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ q1-36 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) large)))))
                  omega -splitDisjunctions
          · have branch4 : 0 ≤ t0-195 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3)) (Int.add_nonneg branch2 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hf9))) (Int.add_nonneg hv9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-40 := by omega -splitDisjunctions
    by_cases split : p ≤ 40
    · have branch1 : 0 ≤ -p+40 := by omega -splitDisjunctions
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ c-3 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ p-41 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
      omega -splitDisjunctions

theorem case21101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega -splitDisjunctions
    by_cases split : vertices ≤ 48
    · have branch1 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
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
        · have branch3 : 0 ≤ c-1 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ vertices-49 := by omega -splitDisjunctions
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 49
        · have branch3 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-50 := by omega -splitDisjunctions
          by_cases split : p ≤ 35
          · have branch4 : 0 ≤ -p+35 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-36 := by omega -splitDisjunctions
            by_cases split : c ≤ 0
            · have branch5 : 0 ≤ -c := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) surplus))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ c-1 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ p-37 := by omega -splitDisjunctions
        by_cases split : dd ≤ 122
        · have branch3 : 0 ≤ -dd+122 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hv9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ dd-123 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg hm9 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hvc9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcb)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
  · have branch0 : 0 ≤ p-38 := by omega -splitDisjunctions
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        by_cases split : vertices ≤ 45
        · have branch3 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
          by_cases split : p ≤ 38
          · have branch4 : 0 ≤ -p+38 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ p-39 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
            omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-46 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            by_cases split : p ≤ 38
            · have branch5 : 0 ≤ -p+38 := by omega -splitDisjunctions
              by_cases split : c ≤ -1
              · have branch6 : 0 ≤ -c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg branch6 zc)
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c := by omega -splitDisjunctions
                by_cases split : vertices ≤ 46
                · have branch7 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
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
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ p-39 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
              omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : p ≤ 38
        · have branch3 : 0 ≤ -p+38 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 46
          · have branch4 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-47 := by omega -splitDisjunctions
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-123 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch2 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
                by_cases split : t0 ≤ 192
                · have branch7 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 12
                  · have branch8 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-13 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 191
                    · have branch9 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 13
                      · have branch10 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.add_nonneg branch1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-14 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                        omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-192 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 45
                      · have branch10 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-46 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 30
                        · have branch11 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 47
                          · have branch12 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-31 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                · have branch7 : 0 ≤ t0-193 := by omega -splitDisjunctions
                  by_cases split : n1 ≤ 30
                  · have branch8 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                    by_cases split : vertices ≤ 47
                    · have branch9 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                      apply Or.inl
                      clear excluded
                      exact ⟨by omega, by omega, by omega⟩
                    · have branch9 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9) (Int.add_nonneg branch8 branch7)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg hv4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hcb))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ n1-31 := by omega -splitDisjunctions
                    by_cases split : n0 ≤ 46
                    · have branch9 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.add_nonneg branch3 (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ n0-47 := by omega -splitDisjunctions
                      by_cases split : vertices ≤ 47
                      · have branch10 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                        apply Or.inl
                        clear excluded
                        exact ⟨by omega, by omega, by omega⟩
                      · have branch10 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                        omega -splitDisjunctions
        · have branch3 : 0 ≤ p-39 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
    · have branch1 : 0 ≤ c-2 := by omega -splitDisjunctions
      by_cases split : p ≤ 39
      · have branch2 : 0 ≤ -p+39 := by omega -splitDisjunctions
        by_cases split : c ≤ 2
        · have branch3 : 0 ≤ -c+2 := by omega -splitDisjunctions
          by_cases split : p ≤ 38
          · have branch4 : 0 ≤ -p+38 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 47
            · have branch5 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-48 := by omega -splitDisjunctions
              by_cases split : dd ≤ 123
              · have branch6 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-124 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch1 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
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
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) surplus))))
                    omega -splitDisjunctions
          · have branch4 : 0 ≤ p-39 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 45
            · have branch5 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-46 := by omega -splitDisjunctions
              by_cases split : dd ≤ 123
              · have branch6 : 0 ≤ -dd+123 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-124 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch1 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : m4 ≤ 12
                  · have branch8 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ m4-13 := by omega -splitDisjunctions
                    by_cases split : m4 ≤ 13
                    · have branch9 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                      by_cases split : n4 ≤ 26
                      · have branch10 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch10) (Int.add_nonneg branch9 hqov))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ n4-27 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6)) (Int.add_nonneg branch4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                        omega -splitDisjunctions
                    · have branch9 : 0 ≤ m4-14 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                      omega -splitDisjunctions
        · have branch3 : 0 ≤ c-3 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-40 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
        omega -splitDisjunctions

theorem case21110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  by_cases split : p ≤ 40
  · have branch0 : 0 ≤ -p+40 := by omega -splitDisjunctions
    by_cases split : c ≤ 2
    · have branch1 : 0 ≤ -c+2 := by omega -splitDisjunctions
      by_cases split : p ≤ 39
      · have branch2 : 0 ≤ -p+39 := by omega -splitDisjunctions
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega -splitDisjunctions
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) large)))))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ c-1 := by omega -splitDisjunctions
            by_cases split : vertices ≤ 43
            · have branch5 : 0 ≤ -vertices+43 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch2))) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ vertices-44 := by omega -splitDisjunctions
              by_cases split : dd ≤ 121
              · have branch6 : 0 ≤ -dd+121 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-122 := by omega -splitDisjunctions
                by_cases split : g ≤ 0
                · have branch7 : 0 ≤ -g := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg branch4 hgl))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ g-1 := by omega -splitDisjunctions
                  by_cases split : t0 ≤ 192
                  · have branch8 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch6))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) outside)))))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ t0-193 := by omega -splitDisjunctions
                    by_cases split : q1 ≤ 35
                    · have branch9 : 0 ≤ -q1+35 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd) large))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ q1-36 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch7)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hI) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) outside))))
                      omega -splitDisjunctions
        · have branch3 : 0 ≤ c-2 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ p-40 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal)))))
        omega -splitDisjunctions
    · have branch1 : 0 ≤ c-3 := by omega -splitDisjunctions
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
      omega -splitDisjunctions
  · have branch0 : 0 ≤ p-41 := by omega -splitDisjunctions
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
    omega -splitDisjunctions

theorem case21111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  by_cases split : p ≤ 38
  · have branch0 : 0 ≤ -p+38 := by omega -splitDisjunctions
    by_cases split : p ≤ 37
    · have branch1 : 0 ≤ -p+37 := by omega -splitDisjunctions
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega -splitDisjunctions
        by_cases split : p ≤ 36
        · have branch3 : 0 ≤ -p+36 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 49
          · have branch4 : 0 ≤ -vertices+49 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch3)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ vertices-50 := by omega -splitDisjunctions
            by_cases split : p ≤ 35
            · have branch5 : 0 ≤ -p+35 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-36 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
              omega -splitDisjunctions
        · have branch3 : 0 ≤ p-37 := by omega -splitDisjunctions
          by_cases split : vertices ≤ 47
          · have branch4 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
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
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hcd))))
                  omega -splitDisjunctions
      · have branch2 : 0 ≤ c-1 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 48
        · have branch3 : 0 ≤ -vertices+48 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-49 := by omega -splitDisjunctions
          by_cases split : c ≤ 1
          · have branch4 : 0 ≤ -c+1 := by omega -splitDisjunctions
            by_cases split : p ≤ 36
            · have branch5 : 0 ≤ -p+36 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ p-37 := by omega -splitDisjunctions
              by_cases split : dd ≤ 122
              · have branch6 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ dd-123 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch3))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hf4)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd)))))
                omega -splitDisjunctions
          · have branch4 : 0 ≤ c-2 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
            omega -splitDisjunctions
    · have branch1 : 0 ≤ p-38 := by omega -splitDisjunctions
      by_cases split : c ≤ 1
      · have branch2 : 0 ≤ -c+1 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 45
        · have branch3 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-46 := by omega -splitDisjunctions
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-122 := by omega -splitDisjunctions
            by_cases split : c ≤ 0
            · have branch5 : 0 ≤ -c := by omega -splitDisjunctions
              by_cases split : c ≤ -1
              · have branch6 : 0 ≤ -c-1 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg branch6 zc)
                omega -splitDisjunctions
              · have branch6 : 0 ≤ c := by omega -splitDisjunctions
                by_cases split : vertices ≤ 46
                · have branch7 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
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
                  apply Or.inl
                  clear excluded
                  exact ⟨by omega, by omega, by omega⟩
                · have branch7 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                  omega -splitDisjunctions
            · have branch5 : 0 ≤ c-1 := by omega -splitDisjunctions
              by_cases split : vertices ≤ 46
              · have branch6 : 0 ≤ -vertices+46 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ vertices-47 := by omega -splitDisjunctions
                by_cases split : dd ≤ 122
                · have branch7 : 0 ≤ -dd+122 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch5) surplus))
                  omega -splitDisjunctions
                · have branch7 : 0 ≤ dd-123 := by omega -splitDisjunctions
                  by_cases split : g ≤ 0
                  · have branch8 : 0 ≤ -g := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch8) (Int.add_nonneg branch5 hgl))
                    omega -splitDisjunctions
                  · have branch8 : 0 ≤ g-1 := by omega -splitDisjunctions
                    by_cases split : t0 ≤ 192
                    · have branch9 : 0 ≤ -t0+192 := by omega -splitDisjunctions
                      by_cases split : m4 ≤ 12
                      · have branch10 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg branch2 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                        omega -splitDisjunctions
                      · have branch10 : 0 ≤ m4-13 := by omega -splitDisjunctions
                        by_cases split : m4 ≤ 13
                        · have branch11 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                          by_cases split : t0 ≤ 191
                          · have branch12 : 0 ≤ -t0+191 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.add_nonneg branch2 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hl4)))
                            omega -splitDisjunctions
                          · have branch12 : 0 ≤ t0-192 := by omega -splitDisjunctions
                            by_cases split : n1 ≤ 30
                            · have branch13 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                              by_cases split : n0 ≤ 45
                              · have branch14 : 0 ≤ -n0+45 := by omega -splitDisjunctions
                                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2) branch0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                omega -splitDisjunctions
                              · have branch14 : 0 ≤ n0-46 := by omega -splitDisjunctions
                                by_cases split : vertices ≤ 47
                                · have branch15 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                                  apply Or.inl
                                  clear excluded
                                  exact ⟨by omega, by omega, by omega⟩
                                · have branch15 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch15) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch14) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                                  omega -splitDisjunctions
                            · have branch13 : 0 ≤ n1-31 := by omega -splitDisjunctions
                              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch13) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                              omega -splitDisjunctions
                        · have branch11 : 0 ≤ m4-14 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) zd)) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                          omega -splitDisjunctions
                    · have branch9 : 0 ≤ t0-193 := by omega -splitDisjunctions
                      by_cases split : n0 ≤ 46
                      · have branch10 : 0 ≤ -n0+46 := by omega -splitDisjunctions
                        by_cases split : n1 ≤ 30
                        · have branch11 : 0 ≤ -n1+30 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 47
                          · have branch12 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch12) (Int.add_nonneg branch11 branch9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv4) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hcd))))
                            omega -splitDisjunctions
                        · have branch11 : 0 ≤ n1-31 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch10) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) branch0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
                      · have branch10 : 0 ≤ n0-47 := by omega -splitDisjunctions
                        by_cases split : m4 ≤ 11
                        · have branch11 : 0 ≤ -m4+11 := by omega -splitDisjunctions
                          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch11) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2))) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                          omega -splitDisjunctions
                        · have branch11 : 0 ≤ m4-12 := by omega -splitDisjunctions
                          by_cases split : vertices ≤ 47
                          · have branch12 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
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
                            apply Or.inl
                            clear excluded
                            exact ⟨by omega, by omega, by omega⟩
                          · have branch12 : 0 ≤ vertices-48 := by omega -splitDisjunctions
                            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch12) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hv9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                            omega -splitDisjunctions
      · have branch2 : 0 ≤ c-2 := by omega -splitDisjunctions
        by_cases split : vertices ≤ 47
        · have branch3 : 0 ≤ -vertices+47 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hphys) surplus)))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ vertices-48 := by omega -splitDisjunctions
          by_cases split : c ≤ 2
          · have branch4 : 0 ≤ -c+2 := by omega -splitDisjunctions
            by_cases split : dd ≤ 123
            · have branch5 : 0 ≤ -dd+123 := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ dd-124 := by omega -splitDisjunctions
              by_cases split : g ≤ 0
              · have branch6 : 0 ≤ -g := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.add_nonneg branch2 hgl))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ g-1 := by omega -splitDisjunctions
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
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hvc9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) surplus))))
                  omega -splitDisjunctions
          · have branch4 : 0 ≤ c-3 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega -splitDisjunctions
  · have branch0 : 0 ≤ p-39 := by omega -splitDisjunctions
    by_cases split : c ≤ 2
    · have branch1 : 0 ≤ -c+2 := by omega -splitDisjunctions
      by_cases split : vertices ≤ 45
      · have branch2 : 0 ≤ -vertices+45 := by omega -splitDisjunctions
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqfinal) surplus))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ c-2 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hphys) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
          omega -splitDisjunctions
      · have branch2 : 0 ≤ vertices-46 := by omega -splitDisjunctions
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega -splitDisjunctions
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hv4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) surplus))))
          omega -splitDisjunctions
        · have branch3 : 0 ≤ c-2 := by omega -splitDisjunctions
          by_cases split : dd ≤ 123
          · have branch4 : 0 ≤ -dd+123 := by omega -splitDisjunctions
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) surplus))
            omega -splitDisjunctions
          · have branch4 : 0 ≤ dd-124 := by omega -splitDisjunctions
            by_cases split : g ≤ 0
            · have branch5 : 0 ≤ -g := by omega -splitDisjunctions
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg branch3 hgl))
              omega -splitDisjunctions
            · have branch5 : 0 ≤ g-1 := by omega -splitDisjunctions
              by_cases split : m4 ≤ 12
              · have branch6 : 0 ≤ -m4+12 := by omega -splitDisjunctions
                have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch6) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1))) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
                omega -splitDisjunctions
              · have branch6 : 0 ≤ m4-13 := by omega -splitDisjunctions
                by_cases split : m4 ≤ 13
                · have branch7 : 0 ≤ -m4+13 := by omega -splitDisjunctions
                  by_cases split : p ≤ 39
                  · have branch8 : 0 ≤ -p+39 := by omega -splitDisjunctions
                    by_cases split : n4 ≤ 26
                    · have branch9 : 0 ≤ -n4+26 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch9) (Int.add_nonneg branch7 hqov))
                      omega -splitDisjunctions
                    · have branch9 : 0 ≤ n4-27 := by omega -splitDisjunctions
                      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) branch9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1) (Int.add_nonneg branch0 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
                      omega -splitDisjunctions
                  · have branch8 : 0 ≤ p-40 := by omega -splitDisjunctions
                    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 27 by decide) branch8) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch6) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch2))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hvc9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                    omega -splitDisjunctions
                · have branch7 : 0 ≤ m4-14 := by omega -splitDisjunctions
                  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch7) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
                  omega -splitDisjunctions
    · have branch1 : 0 ≤ c-3 := by omega -splitDisjunctions
      by_cases split : p ≤ 39
      · have branch2 : 0 ≤ -p+39 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
        omega -splitDisjunctions
      · have branch2 : 0 ≤ p-40 := by omega -splitDisjunctions
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hf4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) surplus)))))
        omega -splitDisjunctions

end Matmul4x4.Proofs.Cap448FamilyCounts
