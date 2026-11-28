import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case21000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 large)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · apply splitInteger vertices (51) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · cutSum (weight 4 branch4), (weight 10 branch3), (weight 5 branch2), (weight 10 hc4), (weight 10 he), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hv9), (weight 10 hqb), (weight 10 hca), (weight 4 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger c (-1) <;> intro branch5
            · cutSum branch5, zc
            · apply splitInteger vertices (50) <;> intro branch6
              · exact excluded (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)
              · cutSum (weight 2 branch6), (weight 2 branch4), (weight 5 branch3), (weight 5 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
        · apply splitInteger vertices (50) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch3), surplus
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch3, hgl
                · apply splitInteger vertices (51) <;> intro branch8
                  · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                  · cutSum (weight 22 branch8), (weight 36 branch6), (weight 41 branch5), (weight 20 hc4), (weight 20 he), (weight 2 hreserve0), (weight 10 hreserve1), (weight 20 hcap), hcopyR4, (weight 18 hv4), (weight 2 hv9), hvc9, (weight 20 hqb), (weight 17 hcc)
            · cutSum (weight 7 branch5), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqb), (weight 4 hcc), (weight 3 surplus)
  · apply splitInteger vertices (47) <;> intro branch1
    · apply splitInteger p (37) <;> intro branch2
      · cutSum (weight 8 branch2), (weight 4 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger p (38) <;> intro branch3
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger vertices (46) <;> intro branch5
            · apply splitInteger c (0) <;> intro branch6
              · cutSum (weight 5 branch6), (weight 10 branch2), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
              · cutSum (weight 5 branch6), (weight 4 branch5), (weight 8 branch3), (weight 4 hphys), surplus
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 2 branch6), (weight 2 branch5), (weight 5 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb), surplus
              · cutSum (weight 4 branch6), (weight 5 branch4), branch2, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
          · cutSum (weight 5 branch4), (weight 8 branch3), (weight 4 branch1), (weight 4 hphys), surplus
        · cutSum (weight 25 branch3), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf9), (weight 5 hl4), (weight 4 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 7 surplus)
    · apply splitInteger dd (121) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 zc), surplus
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 4 branch2), branch0, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf9), hl4, (weight 2 hqb)
          · apply splitInteger p (37) <;> intro branch5
            · apply splitInteger vertices (48) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 8 branch5), (weight 5 branch4), (weight 4 hphys), surplus
              · apply splitInteger vertices (49) <;> intro branch7
                · apply splitInteger c (1) <;> intro branch8
                  · apply splitInteger dd (122) <;> intro branch9
                    · cutSum (weight 4 branch9), (weight 5 branch4), surplus
                    · apply splitInteger g (0) <;> intro branch10
                      · cutSum (weight 4 branch10), branch4, hgl
                      · apply splitInteger t0 (191) <;> intro branch11
                        · apply splitInteger m4 (12) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch9), branch8, (weight 2 branch0), (weight 2 hreserve0), hl4
                          · apply splitInteger m4 (13) <;> intro branch13
                            · apply splitInteger t0 (190) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch13), (weight 2 branch9), branch8, (weight 2 branch0), (weight 2 hreserve0), hl4
                              · cutSum (weight 4 branch14), (weight 4 branch12), (weight 3 branch9), (weight 8 branch8), branch6, (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb)
                            · cutSum (weight 2 branch13), (weight 4 branch9), (weight 6 branch8), branch0, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb)
                        · cutSum (weight 4 branch11), (weight 3 branch9), (weight 4 branch8), branch6, (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb), (weight 4 hqfinal)
                  · cutSum (weight 5 branch8), (weight 4 branch7), (weight 8 branch5), (weight 4 hphys), surplus
                · apply splitInteger dd (123) <;> intro branch8
                  · apply splitInteger c (1) <;> intro branch9
                    · cutSum (weight 5 branch9), (weight 4 branch7), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqb), surplus
                    · cutSum (weight 5 branch9), (weight 4 branch8), surplus
                  · apply splitInteger g (1) <;> intro branch9
                    · apply splitInteger m4 (12) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 4 branch8), (weight 3 branch3), branch0, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf9), hl4, (weight 2 hqb), (weight 2 hqfinal)
                      · apply splitInteger n4 (26) <;> intro branch11
                        · apply splitInteger g (0) <;> intro branch12
                          · cutSum (weight 4 branch12), branch11, hc4, hgl
                          · apply splitInteger n0 (43) <;> intro branch13
                            · cutSum (weight 2 branch13), (weight 4 branch8), (weight 8 branch3), branch0, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqb)
                            · apply splitInteger m4 (14) <;> intro branch14
                              · apply splitInteger c (1) <;> intro branch15
                                · cutSum branch15, branch11, hc4
                                · apply splitInteger vertices (50) <;> intro branch16
                                  · exact excluded (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))
                                  · cutSum (weight 4 branch16), branch13, branch11, (weight 2 branch3), (weight 9 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, (weight 2 hqb), hqov
                              · cutSum (weight 2 branch14), (weight 4 branch8), (weight 6 branch3), branch0, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb)
                        · cutSum (weight 2 branch11), (weight 4 branch8), (weight 3 branch3), branch0, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                    · cutSum (weight 4 branch9), branch3, hgu
            · apply splitInteger dd (123) <;> intro branch6
              · cutSum (weight 2 branch6), (weight 5 branch5), (weight 2 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb), surplus
              · apply splitInteger g (1) <;> intro branch7
                · apply splitInteger p (38) <;> intro branch8
                  · apply splitInteger c (1) <;> intro branch9
                    · cutSum (weight 5 branch9), (weight 4 branch6), branch5, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                    · apply splitInteger g (0) <;> intro branch10
                      · cutSum (weight 4 branch10), branch9, hgl
                      · apply splitInteger vertices (48) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                        · cutSum (weight 8 branch11), (weight 4 branch6), (weight 19 branch5), (weight 10 branch3), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hl9), (weight 4 hv4), (weight 2 hvc9), (weight 6 hqb), (weight 2 hqov)
                  · cutSum (weight 19 branch8), (weight 5 branch3), (weight 8 branch1), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hl9), (weight 4 hv4), (weight 2 hvc9), (weight 6 hqb), (weight 2 hqov), surplus
                · cutSum (weight 4 branch7), branch3, hgu
        · apply splitInteger p (37) <;> intro branch4
          · cutSum (weight 9 branch4), (weight 12 branch3), (weight 2 hc1), (weight 6 he), (weight 2 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf9), (weight 2 hm9), (weight 6 hqb), (weight 2 hqov), (weight 4 hca), (weight 4 surplus)
          · cutSum (weight 3 branch4), (weight 5 branch3), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf9), (weight 2 hm9), (weight 2 hl4), (weight 6 hqb), (weight 2 hqov), (weight 3 surplus)

theorem case21010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 large)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · cutSum (weight 12 branch3), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 13 zc), (weight 16 hf4), (weight 2 hm9), (weight 6 hvc9), (weight 16 hqb), (weight 8 hcd), (weight 9 surplus)
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · cutSum (weight 18 branch4), (weight 19 branch1), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 2 hf4), (weight 6 hf9), hm9, (weight 3 hl4), (weight 8 hqb), hcd
    · apply splitInteger vertices (48) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
      · cutSum (weight 12 branch2), (weight 13 branch1), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 4 hf4), (weight 8 hm9), (weight 12 hv4), (weight 16 hqb), (weight 8 hcd), (weight 9 surplus)
  · apply splitInteger vertices (46) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 5 branch2), (weight 4 branch1), (weight 4 hphys), surplus
        · cutSum (weight 25 branch3), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 7 surplus)
    · apply splitInteger c (1) <;> intro branch2
      · apply splitInteger dd (122) <;> intro branch3
        · cutSum (weight 2 branch3), (weight 2 branch1), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb), surplus
        · cutSum (weight 4 branch3), (weight 5 branch2), branch0, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 7 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
        · cutSum (weight 71 branch3), (weight 48 branch1), (weight 10 hc1), (weight 30 he), (weight 30 hreserve0), (weight 15 hreserve1), (weight 30 hcap), (weight 12 hf4), (weight 8 hv4), (weight 20 hvc9), (weight 30 hqb), (weight 10 hqov), (weight 10 hcd), (weight 8 surplus)

theorem case21100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 large)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · cutSum (weight 12 branch3), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 13 zc), (weight 8 hf4), (weight 8 hf9), (weight 2 hm9), (weight 6 hvc9), (weight 16 hqb), (weight 8 hcb), (weight 9 surplus)
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · cutSum (weight 18 branch4), (weight 19 branch1), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), hf4, (weight 7 hf9), hm9, (weight 3 hl4), (weight 8 hqb), hcb
    · apply splitInteger vertices (48) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
      · cutSum (weight 12 branch2), (weight 13 branch1), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 4 hf4), (weight 8 hm9), (weight 4 hv4), (weight 8 hv9), (weight 16 hqb), (weight 8 hcb), (weight 9 surplus)
  · apply splitInteger p (38) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
      · apply splitInteger vertices (46) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 8 branch1), (weight 4 hphys), surplus
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), surplus
            · cutSum (weight 4 branch5), (weight 5 branch4), branch0, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
          · cutSum (weight 7 branch4), (weight 6 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 4 hqb), (weight 2 hcb), (weight 3 surplus)
    · cutSum (weight 25 branch1), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf9), (weight 5 hl4), (weight 4 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 7 surplus)

theorem case21110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 large)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · cutSum (weight 12 branch3), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 13 zc), (weight 16 hf4), (weight 2 hm9), (weight 6 hvc9), (weight 16 hqb), (weight 8 hcd), (weight 9 surplus)
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · cutSum (weight 18 branch4), (weight 19 branch1), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 2 hf4), (weight 6 hf9), hm9, (weight 3 hl4), (weight 8 hqb), hcd
    · apply splitInteger vertices (48) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
      · cutSum (weight 12 branch2), (weight 13 branch1), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 4 hf4), (weight 8 hm9), (weight 12 hv4), (weight 16 hqb), (weight 8 hcd), (weight 9 surplus)
  · apply splitInteger vertices (46) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 5 branch2), (weight 4 branch1), (weight 4 hphys), surplus
        · cutSum (weight 25 branch3), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 7 surplus)
    · apply splitInteger c (1) <;> intro branch2
      · apply splitInteger dd (122) <;> intro branch3
        · cutSum (weight 2 branch3), (weight 2 branch1), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb), surplus
        · cutSum (weight 4 branch3), (weight 5 branch2), branch0, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 7 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
        · cutSum (weight 71 branch3), (weight 48 branch1), (weight 10 hc1), (weight 30 he), (weight 30 hreserve0), (weight 15 hreserve1), (weight 30 hcap), (weight 12 hf4), (weight 8 hv4), (weight 20 hvc9), (weight 30 hqb), (weight 10 hqov), (weight 10 hcd), (weight 8 surplus)

end Matmul4x4.Proofs.FiveFamilyCounts
