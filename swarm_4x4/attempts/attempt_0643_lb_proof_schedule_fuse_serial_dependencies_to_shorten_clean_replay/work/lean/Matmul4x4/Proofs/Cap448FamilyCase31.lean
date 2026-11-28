import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.Cap448FamilyTypes

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case01000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (35) <;> intro branch0
  · apply splitInteger vertices (51) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger dd (121) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 zc), surplus
      · apply splitInteger c (0) <;> intro branch3
        · apply splitInteger d (2) <;> intro branch4
          · apply splitInteger m4 (15) <;> intro branch5
            · apply splitInteger n4 (28) <;> intro branch6
              · apply splitInteger n1 (31) <;> intro branch7
                · apply splitInteger q1 (35) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 4 branch7), (weight 4 branch5), branch2, (weight 3 branch1), (weight 2 hreserve1), hf4, (weight 3 hv4)
                  · apply splitInteger p (34) <;> intro branch9
                    · cutSum (weight 2 branch9), branch7, branch5, branch4, branch2, hf4
                    · apply splitInteger c (-1) <;> intro branch10
                      · cutSum branch10, zc
                      · apply splitInteger vertices (52) <;> intro branch11
                        · exact excluded (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)
                        · cutSum branch11, branch7, branch5, branch4, hv4
                · cutSum (weight 5 branch7), branch5, (weight 6 branch3), (weight 13 branch2), (weight 6 hspill), (weight 5 hreserve0), (weight 3 hreserve1), (weight 6 hcap), hf4, (weight 5 hm9), (weight 6 hqfinal), hcc
              · cutSum (weight 10 branch6), branch4, (weight 10 branch3), (weight 18 branch2), (weight 12 branch1), (weight 10 hspill), hreserve0, (weight 5 hreserve1), (weight 10 hcap), hv4, (weight 9 hv9), hvc9, (weight 9 hca)
            · cutSum (weight 5 branch5), (weight 17 branch3), (weight 13 branch2), (weight 5 hc1), (weight 6 hc4), (weight 6 hspill), (weight 5 hreserve0), (weight 3 hreserve1), (weight 6 hcap), hf4, (weight 5 hm9), hcc
          · cutSum (weight 2 branch4), (weight 4 branch3), (weight 4 branch2), branch0, (weight 2 hc1), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hqfinal), (weight 2 hcc)
        · apply splitInteger vertices (52) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger p (34) <;> intro branch6
              · cutSum (weight 10 branch6), (weight 7 branch3), (weight 4 hc4), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hcc), (weight 3 surplus)
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch3), surplus
                · cutSum (weight 4 branch7), (weight 4 branch5), (weight 2 branch4), branch0, (weight 2 hc4), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hcc)
            · cutSum (weight 7 branch5), (weight 10 branch0), (weight 4 hc4), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hcc), (weight 3 surplus)
  · apply splitInteger vertices (49) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · cutSum (weight 8 branch2), (weight 4 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 20 branch3), (weight 16 hc1), (weight 16 hspill), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 16 hqfinal), (weight 9 surplus)
        · apply splitInteger p (37) <;> intro branch4
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger c (0) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 4 branch3), (weight 9 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
              · apply splitInteger vertices (48) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch6), (weight 8 branch4), (weight 4 hphys), surplus
                · cutSum (weight 4 branch7), (weight 4 branch5), (weight 9 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
            · cutSum (weight 5 branch5), (weight 8 branch4), (weight 4 branch1), (weight 4 hphys), surplus
          · cutSum (weight 13 branch4), (weight 4 branch3), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 8 hm9), (weight 2 hvc9), (weight 10 hqfinal), (weight 4 surplus)
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (50) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 8 branch2), (weight 4 hphys), surplus
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 20 branch3), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
            · apply splitInteger c (0) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 4 branch5), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch6, hgl
                · apply splitInteger vertices (51) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                  · cutSum (weight 4 branch8), (weight 4 branch4), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
          · apply splitInteger vertices (51) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch2), (weight 4 hphys), surplus
            · apply splitInteger c (2) <;> intro branch6
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger m4 (16) <;> intro branch9
                    · apply splitInteger vertices (52) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))
                      · cutSum (weight 4 branch10), (weight 4 branch6), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                    · cutSum (weight 4 branch9), (weight 12 branch7), (weight 12 branch6), (weight 3 branch0), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 2 hqov)
              · cutSum (weight 12 branch6), (weight 9 branch2), (weight 2 hc1), (weight 6 hspill), (weight 2 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hqov), (weight 4 hcc), (weight 4 surplus)
      · cutSum (weight 13 branch2), (weight 4 branch1), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 8 hm9), (weight 2 hvc9), (weight 10 hqfinal), (weight 4 surplus)

theorem case01010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · apply splitInteger vertices (51) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (34) <;> intro branch4
          · cutSum (weight 6 branch4), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
          · cutSum (weight 13 branch4), (weight 14 branch3), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 5 hcd), (weight 4 surplus)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 zc), surplus
        · apply splitInteger c (0) <;> intro branch4
          · apply splitInteger c (-1) <;> intro branch5
            · cutSum branch5, zc
            · apply splitInteger vertices (50) <;> intro branch6
              · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
              · cutSum (weight 4 branch6), (weight 4 branch4), (weight 2 branch3), (weight 5 branch2), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, hcd
          · apply splitInteger vertices (50) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch0), (weight 4 hphys), surplus
            · cutSum (weight 14 branch5), (weight 13 branch2), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 5 hcd), (weight 4 surplus)
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 20 branch2), (weight 16 hc1), (weight 16 hspill), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 16 hqfinal), (weight 9 surplus)
      · cutSum (weight 4 branch2), (weight 4 branch1), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
    · apply splitInteger p (37) <;> intro branch2
      · apply splitInteger vertices (48) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 branch1), (weight 4 hphys), surplus
        · apply splitInteger c (1) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 4 branch3), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
          · cutSum (weight 12 branch4), (weight 5 branch2), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
      · cutSum (weight 15 branch2), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

theorem case01100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger p (35) <;> intro branch1
    · apply splitInteger vertices (51) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger p (34) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
        · cutSum (weight 13 branch3), (weight 14 branch2), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 3 hm9), (weight 5 hv4), (weight 5 hv9), (weight 2 hvc9), (weight 5 hcb), (weight 4 surplus)
    · apply splitInteger vertices (49) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 zc), surplus
        · apply splitInteger c (0) <;> intro branch4
          · apply splitInteger c (-1) <;> intro branch5
            · cutSum branch5, zc
            · apply splitInteger vertices (50) <;> intro branch6
              · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
              · cutSum (weight 4 branch6), (weight 4 branch4), (weight 2 branch3), (weight 5 branch1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, hcb
          · apply splitInteger vertices (50) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch0), (weight 4 hphys), surplus
            · cutSum (weight 14 branch5), (weight 13 branch1), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), hf4, (weight 5 hf9), (weight 4 hv4), (weight 5 hvc9), (weight 5 hcb), (weight 4 surplus)
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 20 branch2), (weight 16 hc1), (weight 16 hspill), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 16 hqfinal), (weight 9 surplus)
      · cutSum (weight 4 branch2), (weight 4 branch1), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
    · apply splitInteger p (37) <;> intro branch2
      · apply splitInteger c (1) <;> intro branch3
        · apply splitInteger vertices (48) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch2), (weight 5 branch1), (weight 4 hphys), surplus
          · cutSum (weight 4 branch4), (weight 4 branch3), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · cutSum (weight 12 branch3), (weight 5 branch2), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hf4), (weight 2 hf9), (weight 4 hm9), (weight 2 hqov), (weight 2 hcb), (weight 4 surplus)
      · cutSum (weight 15 branch2), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

theorem case01110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · apply splitInteger vertices (51) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (34) <;> intro branch4
          · cutSum (weight 6 branch4), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
          · cutSum (weight 13 branch4), (weight 14 branch3), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 5 hcd), (weight 4 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger c (-1) <;> intro branch5
            · cutSum branch5, zc
            · apply splitInteger vertices (50) <;> intro branch6
              · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
              · cutSum (weight 4 branch6), (weight 2 branch4), (weight 4 branch3), (weight 5 branch2), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, hcd
        · apply splitInteger vertices (50) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
          · cutSum (weight 14 branch4), (weight 13 branch2), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 5 hcd), (weight 4 surplus)
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 20 branch2), (weight 16 hc1), (weight 16 hspill), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 16 hqfinal), (weight 9 surplus)
      · cutSum (weight 4 branch2), (weight 4 branch1), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
    · apply splitInteger p (37) <;> intro branch2
      · apply splitInteger vertices (48) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 branch1), (weight 4 hphys), surplus
        · apply splitInteger c (1) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 4 branch3), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
          · cutSum (weight 12 branch4), (weight 5 branch2), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
      · cutSum (weight 15 branch2), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case11000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger p (35) <;> intro branch1
    · apply splitInteger vertices (51) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 zc), surplus
        · apply splitInteger c (0) <;> intro branch4
          · apply splitInteger d (3) <;> intro branch5
            · apply splitInteger m4 (14) <;> intro branch6
              · apply splitInteger n4 (28) <;> intro branch7
                · apply splitInteger vertices (52) <;> intro branch8
                  · apply splitInteger n1 (31) <;> intro branch9
                    · apply splitInteger q1 (36) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 4 branch9), (weight 4 branch6), branch3, (weight 3 branch2), (weight 2 hreserve1), hf4, (weight 3 hv4)
                      · apply splitInteger p (34) <;> intro branch11
                        · cutSum (weight 2 branch11), branch8, branch3, hphys
                        · apply splitInteger c (-1) <;> intro branch12
                          · cutSum branch12, zc
                          · exact excluded (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)
                    · apply splitInteger d (2) <;> intro branch10
                      · apply splitInteger n1 (32) <;> intro branch11
                        · apply splitInteger q1 (35) <;> intro branch12
                          · cutSum (weight 4 branch12), (weight 4 branch11), (weight 4 branch6), branch3, (weight 3 branch2), (weight 2 hreserve1), hf4, (weight 3 hv4)
                          · apply splitInteger p (34) <;> intro branch13
                            · cutSum (weight 2 branch13), branch8, branch3, hphys
                            · apply splitInteger c (-1) <;> intro branch14
                              · cutSum branch14, zc
                              · exact excluded (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)
                        · cutSum (weight 4 branch11), branch8, (weight 4 branch4), (weight 9 branch3), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hm9), hphys, (weight 4 hqfinal)
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch4), (weight 4 branch3), branch1, (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hqfinal), (weight 2 hcc)
                  · cutSum (weight 12 branch8), (weight 10 branch6), branch5, (weight 10 branch4), (weight 18 branch3), (weight 10 hspill), hreserve0, (weight 5 hreserve1), (weight 10 hcap), hv4, (weight 9 hv9), hvc9, (weight 10 hqfinal), (weight 9 hca)
                · cutSum (weight 2 branch7), (weight 2 branch4), (weight 4 branch3), (weight 2 branch2), branch1, (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hca)
              · apply splitInteger m4 (15) <;> intro branch7
                · apply splitInteger d (2) <;> intro branch8
                  · apply splitInteger n1 (31) <;> intro branch9
                    · apply splitInteger q1 (35) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 4 branch9), (weight 4 branch7), branch3, (weight 3 branch2), (weight 2 hreserve1), hf4, (weight 3 hv4)
                      · apply splitInteger p (34) <;> intro branch11
                        · cutSum (weight 2 branch11), branch9, branch8, branch7, branch3, hf4
                        · apply splitInteger c (-1) <;> intro branch12
                          · cutSum branch12, zc
                          · apply splitInteger vertices (52) <;> intro branch13
                            · exact excluded (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)
                            · cutSum branch13, branch9, branch8, branch7, hv4
                    · cutSum (weight 5 branch9), (weight 5 branch6), (weight 12 branch4), (weight 13 branch3), (weight 6 hc4), (weight 6 hspill), (weight 5 hreserve0), (weight 3 hreserve1), (weight 6 hcap), hf4, (weight 5 hm9), hcc
                  · cutSum (weight 2 branch8), (weight 2 branch6), (weight 6 branch4), (weight 4 branch3), branch1, (weight 2 hc1), (weight 2 hc4), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hcc)
                · cutSum (weight 5 branch7), (weight 17 branch4), (weight 13 branch3), (weight 5 hc1), (weight 6 hc4), (weight 6 hspill), (weight 5 hreserve0), (weight 3 hreserve1), (weight 6 hcap), hf9, (weight 5 hm9), hca
            · cutSum (weight 2 branch5), (weight 4 branch4), (weight 4 branch3), branch1, (weight 2 hc1), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hqfinal), (weight 2 hcc)
          · apply splitInteger vertices (52) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch1), (weight 4 hphys), surplus
            · apply splitInteger c (1) <;> intro branch6
              · apply splitInteger p (34) <;> intro branch7
                · cutSum (weight 10 branch7), (weight 7 branch4), (weight 4 hc4), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hcc), (weight 3 surplus)
                · apply splitInteger dd (122) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 5 branch4), surplus
                  · cutSum (weight 4 branch8), (weight 4 branch6), (weight 2 branch5), branch1, (weight 2 hc4), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hcc)
              · cutSum (weight 7 branch6), (weight 10 branch1), (weight 4 hc4), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hcc), (weight 3 surplus)
    · apply splitInteger c (0) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · apply splitInteger p (36) <;> intro branch4
          · cutSum (weight 8 branch4), (weight 4 branch3), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger vertices (47) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 zc), surplus
              · apply splitInteger m4 (14) <;> intro branch7
                · apply splitInteger n4 (28) <;> intro branch8
                  · apply splitInteger n0 (45) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch7), (weight 4 branch6), branch4, (weight 6 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqfinal)
                    · apply splitInteger t0 (190) <;> intro branch10
                      · apply splitInteger n0 (46) <;> intro branch11
                        · apply splitInteger t0 (189) <;> intro branch12
                          · apply splitInteger q1 (34) <;> intro branch13
                            · cutSum (weight 8 branch13), branch11, branch7, (weight 2 branch6), (weight 4 hreserve1), (weight 6 zd), hm4
                            · apply splitInteger c (-1) <;> intro branch14
                              · cutSum branch14, zc
                              · apply splitInteger vertices (48) <;> intro branch15
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                                · cutSum (weight 2 branch15), (weight 2 branch12), branch9, branch7, (weight 6 branch4), (weight 2 hreserve0), hvc4
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch6), (weight 5 branch2), branch0, (weight 2 hc1), (weight 2 hspill), hreserve1, (weight 2 hcap), hl9, (weight 2 hqfinal)
                        · apply splitInteger q1 (34) <;> intro branch12
                          · cutSum (weight 2 branch12), branch4, hreserve1, (weight 2 zd)
                          · apply splitInteger c (-1) <;> intro branch13
                            · cutSum branch13, zc
                            · apply splitInteger vertices (48) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                              · cutSum (weight 4 branch14), (weight 9 branch4), (weight 4 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                      · cutSum (weight 4 branch10), (weight 3 branch6), branch5, (weight 4 branch2), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqfinal)
                  · apply splitInteger m4 (13) <;> intro branch9
                    · apply splitInteger n4 (29) <;> intro branch10
                      · apply splitInteger n0 (46) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch8), (weight 4 branch6), branch4, (weight 6 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9
                        · apply splitInteger t0 (190) <;> intro branch12
                          · apply splitInteger q1 (34) <;> intro branch13
                            · cutSum (weight 2 branch13), branch4, hreserve1, (weight 2 zd)
                            · apply splitInteger c (-1) <;> intro branch14
                              · cutSum branch14, zc
                              · apply splitInteger vertices (48) <;> intro branch15
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                                · cutSum (weight 2 branch15), (weight 2 branch12), branch11, branch9, (weight 6 branch4), (weight 2 hreserve0), hvc4
                          · cutSum (weight 4 branch12), (weight 3 branch6), branch5, (weight 4 branch2), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqfinal)
                      · cutSum (weight 2 branch10), (weight 4 branch6), branch4, (weight 3 branch2), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf9), hl4
                    · cutSum (weight 2 branch9), (weight 2 branch8), (weight 4 branch6), branch4, (weight 4 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9)
                · cutSum (weight 2 branch7), (weight 4 branch6), branch4, (weight 6 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9)
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger p (36) <;> intro branch5
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (50) <;> intro branch7
                · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                · cutSum (weight 4 branch7), (weight 4 branch2), (weight 9 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
            · cutSum (weight 9 branch5), (weight 4 branch3), (weight 4 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
      · apply splitInteger p (36) <;> intro branch3
        · apply splitInteger vertices (50) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 branch2), (weight 4 hphys), surplus
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch2), surplus
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch2, hgl
                · apply splitInteger t0 (188) <;> intro branch8
                  · apply splitInteger m4 (15) <;> intro branch9
                    · apply splitInteger n0 (43) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 6 branch6), (weight 7 branch5), (weight 5 branch3), (weight 2 hc1), (weight 2 hc4), (weight 2 hspill), hreserve1, (weight 2 hcap), hl4, (weight 2 hcc)
                      · apply splitInteger d (3) <;> intro branch11
                        · apply splitInteger vertices (51) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                          · cutSum (weight 2 branch12), branch11, branch9, branch8, (weight 3 branch1), hreserve0, hvc4
                        · apply splitInteger vertices (51) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                          · cutSum (weight 4 branch12), (weight 4 branch5), (weight 9 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                    · apply splitInteger vertices (51) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                      · cutSum (weight 4 branch10), (weight 2 branch9), (weight 6 branch5), (weight 9 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9)
                  · apply splitInteger vertices (51) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · cutSum (weight 4 branch9), (weight 4 branch5), (weight 9 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
            · apply splitInteger vertices (51) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch3), (weight 4 hphys), surplus
              · apply splitInteger c (2) <;> intro branch7
                · apply splitInteger dd (123) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 5 branch5), surplus
                  · apply splitInteger g (0) <;> intro branch9
                    · cutSum (weight 4 branch9), branch5, hgl
                    · apply splitInteger vertices (52) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))
                      · cutSum (weight 4 branch10), (weight 4 branch7), (weight 9 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                · cutSum (weight 12 branch7), (weight 9 branch3), (weight 2 hc1), (weight 6 hspill), (weight 2 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hqov), (weight 4 hcc), (weight 4 surplus)
        · apply splitInteger vertices (48) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), (weight 8 branch0), (weight 4 hphys), surplus
          · apply splitInteger c (2) <;> intro branch5
            · apply splitInteger vertices (49) <;> intro branch6
              · apply splitInteger c (1) <;> intro branch7
                · apply splitInteger dd (122) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 5 branch2), surplus
                  · apply splitInteger g (0) <;> intro branch9
                    · cutSum (weight 4 branch9), branch2, hgl
                    · apply splitInteger d (1) <;> intro branch10
                      · apply splitInteger n1 (30) <;> intro branch11
                        · apply splitInteger q1 (35) <;> intro branch12
                          · apply splitInteger m4 (15) <;> intro branch13
                            · apply splitInteger t0 (189) <;> intro branch14
                              · cutSum (weight 8 branch14), (weight 8 branch13), (weight 8 branch12), (weight 14 branch8), (weight 2 branch4), (weight 8 hreserve0), (weight 4 hreserve1), (weight 7 hm4), hvc4
                              · apply splitInteger d (0) <;> intro branch15
                                · apply splitInteger q1 (34) <;> intro branch16
                                  · cutSum (weight 2 branch16), branch3, hreserve1, (weight 2 zd)
                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                                · cutSum (weight 2 branch15), (weight 2 branch12), branch3, hreserve1
                            · cutSum (weight 2 branch13), (weight 4 branch8), (weight 6 branch7), branch3, (weight 2 hc1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9)
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                        · cutSum (weight 2 branch11), (weight 4 branch8), (weight 2 branch7), branch3, (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
                      · apply splitInteger t0 (188) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 4 branch8), (weight 8 branch7), (weight 7 branch3), (weight 2 hc1), (weight 2 hc4), (weight 2 hspill), (weight 4 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9
                        · apply splitInteger q1 (36) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch10), branch3, hreserve1
                          · cutSum (weight 2 branch12), (weight 2 branch8), (weight 5 branch7), (weight 4 branch3), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), (weight 2 hcap), hl9, (weight 2 hqfinal)
                · cutSum (weight 5 branch7), (weight 4 branch6), (weight 8 branch0), (weight 4 hphys), surplus
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 16 branch7), (weight 20 branch6), (weight 45 branch3), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 16 branch8), (weight 4 branch7), branch3, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 4 hgl), (weight 2 hm9), (weight 2 hqfinal)
                  · apply splitInteger m4 (15) <;> intro branch9
                    · apply splitInteger m4 (13) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 4 branch7), (weight 3 branch5), branch3, (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf9), hl4, (weight 2 hqfinal)
                      · apply splitInteger t0 (190) <;> intro branch11
                        · apply splitInteger n1 (29) <;> intro branch12
                          · apply splitInteger q1 (36) <;> intro branch13
                            · cutSum (weight 4 branch13), (weight 4 branch12), (weight 4 branch9), branch7, (weight 3 branch6), (weight 2 hreserve1), hf4, (weight 3 hv4)
                            · apply splitInteger n0 (42) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch9), (weight 4 branch7), (weight 6 branch5), branch3, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqfinal)
                              · apply splitInteger t0 (189) <;> intro branch15
                                · apply splitInteger q1 (37) <;> intro branch16
                                  · cutSum (weight 8 branch16), (weight 8 branch15), (weight 8 branch9), (weight 14 branch7), (weight 2 branch6), (weight 8 hreserve0), (weight 4 hreserve1), (weight 7 hm4), hvc4
                                  · apply splitInteger c (1) <;> intro branch17
                                    · cutSum branch17, branch12, hc1
                                    · apply splitInteger vertices (50) <;> intro branch18
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                      · cutSum (weight 2 branch18), (weight 2 branch15), branch14, branch9, (weight 6 branch3), (weight 2 hreserve0), hvc4
                                · apply splitInteger q1 (37) <;> intro branch16
                                  · apply splitInteger c (1) <;> intro branch17
                                    · cutSum branch17, branch12, hc1
                                    · apply splitInteger vertices (50) <;> intro branch18
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                      · cutSum (weight 4 branch18), (weight 2 branch16), (weight 2 branch11), (weight 2 branch9), (weight 7 branch3), (weight 2 hreserve0), hreserve1, (weight 2 hvc4)
                                  · apply splitInteger n0 (43) <;> intro branch17
                                    · cutSum (weight 2 branch17), (weight 2 branch15), (weight 2 branch7), (weight 5 branch5), branch0, (weight 2 hc1), (weight 2 hspill), hreserve1, (weight 2 hcap), hl9, (weight 2 hqfinal)
                                    · apply splitInteger c (1) <;> intro branch18
                                      · cutSum branch18, branch12, hc1
                                      · apply splitInteger vertices (50) <;> intro branch19
                                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                        · cutSum (weight 4 branch19), (weight 4 branch5), (weight 9 branch3), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                          · cutSum (weight 2 branch12), (weight 4 branch7), (weight 2 branch5), branch3, (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
                        · cutSum (weight 4 branch11), (weight 3 branch7), branch6, (weight 4 branch5), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqfinal)
                    · apply splitInteger n4 (26) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 4 branch7), (weight 4 branch5), branch3, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqov)
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 4 branch7), (weight 4 branch5), branch3, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9)
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch5, hgl
              · apply splitInteger c (3) <;> intro branch7
                · apply splitInteger m4 (16) <;> intro branch8
                  · apply splitInteger n4 (26) <;> intro branch9
                    · cutSum (weight 3 branch9), branch8, hqov
                    · apply splitInteger d (4) <;> intro branch10
                      · apply splitInteger n1 (28) <;> intro branch11
                        · apply splitInteger m4 (15) <;> intro branch12
                          · apply splitInteger q1 (38) <;> intro branch13
                            · cutSum (weight 4 branch13), (weight 4 branch12), (weight 4 branch11), (weight 5 branch5), (weight 6 branch0), (weight 2 hreserve1), (weight 4 hf4), surplus
                            · apply splitInteger vertices (50) <;> intro branch14
                              · cutSum (weight 4 branch14), (weight 5 branch5), (weight 8 branch0), (weight 4 hphys), surplus
                              · apply splitInteger vertices (51) <;> intro branch15
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                · cutSum branch15, branch12, branch11, branch10, hv4
                          · cutSum (weight 2 branch12), (weight 2 branch9), branch5, branch3, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), surplus
                        · cutSum (weight 2 branch11), (weight 3 branch5), branch3, (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal), surplus
                      · cutSum (weight 2 branch10), branch5, branch0, (weight 2 hc1), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hqfinal), (weight 2 hcc), surplus
                  · cutSum (weight 4 branch8), (weight 3 branch5), (weight 3 branch3), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 2 hqov), (weight 3 surplus)
                · cutSum (weight 12 branch7), (weight 9 branch0), (weight 2 hc1), (weight 6 hspill), (weight 2 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hqov), (weight 4 hcc), (weight 4 surplus)
  · apply splitInteger g (0) <;> intro branch1
    · cutSum (weight 20 branch1), (weight 10 branch0), (weight 4 hc1), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 5 hgl), (weight 4 zd), (weight 2 hl9), (weight 4 hqfinal), surplus
    · apply splitInteger m4 (14) <;> intro branch2
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger vertices (47) <;> intro branch4
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger vertices (46) <;> intro branch6
              · cutSum (weight 20 branch6), (weight 20 branch1), (weight 16 hc1), (weight 16 hspill), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 hgu), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 16 hqfinal), (weight 9 surplus)
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 20 branch1), (weight 5 hgu), surplus
                · cutSum (weight 2 branch7), (weight 5 branch5), (weight 5 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqfinal)
            · apply splitInteger p (38) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 5 branch5), (weight 4 branch4), (weight 4 hphys), surplus
              · cutSum (weight 10 branch6), (weight 5 branch3), (weight 4 hc1), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqfinal), surplus
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 20 branch4), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
            · apply splitInteger p (38) <;> intro branch6
              · apply splitInteger c (1) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 4 branch5), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
                · apply splitInteger vertices (48) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                  · cutSum (weight 4 branch8), (weight 4 branch3), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
              · cutSum (weight 9 branch6), (weight 4 branch4), (weight 4 branch3), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · cutSum (weight 2 branch3), (weight 2 branch2), branch0, (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqfinal), surplus
      · apply splitInteger m4 (15) <;> intro branch3
        · apply splitInteger g (1) <;> intro branch4
          · apply splitInteger n0 (42) <;> intro branch5
            · apply splitInteger t0 (190) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 6 branch5), (weight 10 branch3), (weight 7 branch0), (weight 6 hc1), (weight 6 hspill), (weight 10 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 5 hl4), (weight 3 hl9), (weight 6 hqfinal), (weight 4 surplus)
              · cutSum (weight 4 branch6), (weight 4 branch5), (weight 3 branch0), (weight 14 hc1), (weight 14 hspill), (weight 10 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)
            · apply splitInteger vertices (46) <;> intro branch6
              · cutSum (weight 20 branch6), (weight 5 branch2), (weight 16 hc1), (weight 5 hc4), (weight 16 hspill), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 11 hqfinal), (weight 9 surplus)
              · apply splitInteger c (2) <;> intro branch7
                · apply splitInteger vertices (47) <;> intro branch8
                  · apply splitInteger c (1) <;> intro branch9
                    · apply splitInteger dd (122) <;> intro branch10
                      · cutSum (weight 24 branch10), (weight 20 branch6), (weight 10 branch2), (weight 45 branch0), (weight 10 hc1), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 6 surplus)
                      · cutSum (weight 2 branch10), (weight 5 branch9), (weight 5 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqfinal)
                    · apply splitInteger p (38) <;> intro branch10
                      · cutSum (weight 8 branch10), (weight 5 branch9), (weight 4 branch8), (weight 4 hphys), surplus
                      · cutSum (weight 9 branch10), (weight 4 branch7), (weight 4 branch6), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                  · apply splitInteger dd (123) <;> intro branch9
                    · cutSum (weight 16 branch9), (weight 20 branch8), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
                    · apply splitInteger p (38) <;> intro branch10
                      · apply splitInteger c (1) <;> intro branch11
                        · cutSum (weight 4 branch11), (weight 4 branch9), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
                        · apply splitInteger vertices (48) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                          · cutSum (weight 4 branch12), (weight 4 branch7), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                      · cutSum (weight 9 branch10), (weight 4 branch8), (weight 4 branch7), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
                · apply splitInteger p (38) <;> intro branch8
                  · apply splitInteger c (3) <;> intro branch9
                    · apply splitInteger vertices (48) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 8 branch8), (weight 5 branch7), (weight 4 hphys), surplus
                      · apply splitInteger vertices (49) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                        · cutSum (weight 4 branch11), (weight 2 branch9), branch5, branch3, (weight 9 branch0), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, (weight 2 hqfinal)
                    · cutSum (weight 3 branch9), branch5, branch3, branch0, (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hf4, hf9, hm9, (weight 2 hqfinal), surplus
                  · cutSum branch8, branch7, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal), surplus
          · cutSum (weight 124 branch4), (weight 24 branch3), (weight 24 hspill), (weight 20 hreserve0), (weight 12 hreserve1), (weight 24 hcap), (weight 31 hgu), (weight 24 hf9), (weight 10 hl4), (weight 24 hqfinal), (weight 4 hca), (weight 13 surplus)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (47) <;> intro branch5
            · apply splitInteger p (38) <;> intro branch6
              · cutSum (weight 11 branch6), (weight 18 branch5), (weight 10 branch3), (weight 10 hc1), (weight 10 hc4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 zd), (weight 5 hl9), (weight 18 hphys), (weight 7 surplus)
              · cutSum (weight 30 branch6), (weight 15 branch4), (weight 8 branch3), (weight 12 hc1), (weight 12 hspill), (weight 12 hreserve0), (weight 6 hreserve1), (weight 12 hcap), (weight 12 zd), (weight 6 hl9), (weight 4 hqov), (weight 3 surplus)
            · cutSum (weight 12 branch5), (weight 12 branch4), (weight 4 branch3), (weight 27 branch0), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hvc9), (weight 2 hqov)
          · cutSum (weight 3 branch4), (weight 4 branch3), (weight 3 branch0), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 2 hqov), (weight 3 surplus)

theorem case11010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (35) <;> intro branch4
          · apply splitInteger vertices (51) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 zc), (weight 4 hphys), surplus
            · apply splitInteger p (34) <;> intro branch6
              · cutSum (weight 6 branch6), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
              · cutSum (weight 10 branch6), (weight 8 branch5), (weight 3 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 2 hcd), surplus
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (50) <;> intro branch7
                · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                · cutSum (weight 4 branch7), (weight 2 branch5), (weight 5 branch4), (weight 4 branch1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, hcd
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger n0 (45) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 31 branch1), (weight 8 hc1), (weight 8 hc4), (weight 8 hspill), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), hm9, (weight 4 hl4), (weight 3 hl9), hcd
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (48) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                · cutSum (weight 4 branch7), (weight 9 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
    · apply splitInteger c (1) <;> intro branch2
      · apply splitInteger vertices (48) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
        · apply splitInteger p (36) <;> intro branch4
          · apply splitInteger vertices (50) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 branch1), (weight 4 hphys), surplus
            · apply splitInteger p (35) <;> intro branch6
              · cutSum (weight 6 branch6), (weight 7 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
              · cutSum (weight 10 branch6), (weight 8 branch5), (weight 3 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 2 hcd), surplus
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch1), surplus
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch1, hgl
              · apply splitInteger t0 (189) <;> intro branch7
                · cutSum (weight 8 branch7), (weight 30 branch5), (weight 2 branch3), (weight 24 branch2), (weight 8 hc1), (weight 8 hc4), (weight 8 hspill), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hm4), (weight 3 hm9), hvc9, (weight 4 hcd)
                · apply splitInteger n0 (46) <;> intro branch8
                  · cutSum (weight 3 branch8), (weight 2 branch7), (weight 4 branch5), (weight 2 branch3), (weight 5 branch2), (weight 5 branch0), (weight 2 hc1), hc4, (weight 2 hspill), hreserve1, (weight 2 hcap), hvc4, hqfinal, (weight 2 hcd)
                  · apply splitInteger vertices (49) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                    · cutSum (weight 4 branch9), (weight 2 branch5), (weight 5 branch4), (weight 4 branch2), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, hcd
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 8 branch0), (weight 4 hphys), surplus
        · apply splitInteger p (36) <;> intro branch4
          · cutSum (weight 6 branch4), (weight 7 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
          · cutSum (weight 71 branch4), (weight 48 branch3), (weight 10 hc1), (weight 30 hspill), (weight 30 hreserve0), (weight 15 hreserve1), (weight 30 hcap), (weight 12 hf4), (weight 8 hv4), (weight 20 hvc9), (weight 10 hqov), (weight 10 hcd), (weight 8 surplus)
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger vertices (46) <;> intro branch2
      · cutSum (weight 2 branch2), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hphys), (weight 2 hqfinal), surplus
      · apply splitInteger dd (122) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 20 branch2), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
        · cutSum (weight 2 branch3), (weight 5 branch1), (weight 5 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqfinal)
    · apply splitInteger p (38) <;> intro branch2
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 branch1), (weight 4 hphys), surplus
        · apply splitInteger dd (123) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch1), surplus
          · apply splitInteger c (2) <;> intro branch5
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch1, hgl
              · apply splitInteger m4 (15) <;> intro branch7
                · apply splitInteger vertices (48) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                  · cutSum (weight 20 branch8), (weight 10 branch7), (weight 2 branch4), (weight 25 branch0), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hv4), (weight 5 hvc9), (weight 10 hqfinal), (weight 5 hcd), (weight 2 surplus)
                · cutSum (weight 4 branch7), (weight 12 branch5), (weight 12 branch4), (weight 3 branch0), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 2 hqov)
            · cutSum (weight 12 branch5), (weight 5 branch2), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
      · cutSum (weight 15 branch2), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

theorem case11100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger p (35) <;> intro branch3
        · apply splitInteger vertices (51) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger p (34) <;> intro branch5
            · cutSum (weight 6 branch5), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
            · cutSum (weight 26 branch5), (weight 28 branch4), (weight 20 hc4), (weight 20 hspill), (weight 20 hreserve0), (weight 10 hreserve1), (weight 20 hcap), (weight 10 hf9), hm9, (weight 10 hv4), (weight 9 hvc9), (weight 10 hcb), (weight 8 surplus)
        · apply splitInteger vertices (49) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (0) <;> intro branch6
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (50) <;> intro branch8
                  · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                  · cutSum (weight 4 branch8), (weight 4 branch6), (weight 2 branch5), (weight 5 branch3), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, hcb
              · apply splitInteger vertices (50) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch6), (weight 8 branch2), (weight 4 hphys), surplus
                · cutSum (weight 8 branch7), (weight 10 branch3), (weight 3 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hvc9), (weight 2 hcb), surplus
      · apply splitInteger c (0) <;> intro branch3
        · apply splitInteger vertices (47) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (48) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                · cutSum (weight 4 branch7), (weight 4 branch3), (weight 9 branch2), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · apply splitInteger vertices (48) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch3), surplus
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch3, hgl
              · apply splitInteger vertices (49) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                · cutSum (weight 4 branch7), (weight 2 branch5), (weight 5 branch2), (weight 4 branch1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, hcb
    · apply splitInteger vertices (49) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
      · apply splitInteger p (36) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 7 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
        · cutSum (weight 71 branch3), (weight 48 branch2), (weight 10 hc1), (weight 30 hspill), (weight 30 hreserve0), (weight 15 hreserve1), (weight 30 hcap), (weight 10 hf4), (weight 2 hf9), (weight 8 hv9), (weight 20 hvc9), (weight 10 hqov), (weight 10 hcb), (weight 8 surplus)
  · apply splitInteger vertices (47) <;> intro branch1
    · apply splitInteger p (38) <;> intro branch2
      · apply splitInteger c (1) <;> intro branch3
        · apply splitInteger vertices (46) <;> intro branch4
          · cutSum (weight 2 branch4), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hphys), (weight 2 hqfinal), surplus
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 20 branch4), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
            · cutSum (weight 2 branch5), (weight 5 branch3), (weight 5 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqfinal)
        · cutSum (weight 5 branch3), (weight 8 branch2), (weight 4 branch1), (weight 4 hphys), surplus
      · cutSum (weight 15 branch2), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)
    · apply splitInteger dd (123) <;> intro branch2
      · cutSum (weight 16 branch2), (weight 20 branch1), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger g (1) <;> intro branch4
          · apply splitInteger g (0) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 4 branch2), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 4 hgl), (weight 2 hm9), (weight 2 hqfinal)
            · apply splitInteger m4 (15) <;> intro branch6
              · apply splitInteger p (38) <;> intro branch7
                · apply splitInteger c (1) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 4 branch2), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
                  · apply splitInteger vertices (48) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                    · cutSum (weight 20 branch9), (weight 10 branch6), (weight 2 branch2), (weight 25 branch0), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 5 hv4), (weight 5 hv9), (weight 5 hvc9), (weight 10 hqfinal), (weight 5 hcb), (weight 2 surplus)
                · cutSum (weight 9 branch7), (weight 4 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
              · cutSum (weight 4 branch6), (weight 12 branch3), (weight 12 branch2), (weight 3 branch0), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 2 hqov)
          · cutSum (weight 4 branch4), branch3, hgu
        · cutSum (weight 71 branch3), (weight 20 branch1), (weight 16 hc1), (weight 48 hspill), (weight 48 hreserve0), (weight 24 hreserve1), (weight 48 hcap), (weight 16 hf4), (weight 16 hf9), (weight 22 hm9), (weight 10 hvc9), (weight 16 hqov), (weight 16 hcb), (weight 27 surplus)

theorem case11110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (38) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger p (37) <;> intro branch2
      · apply splitInteger vertices (48) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · apply splitInteger vertices (47) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
            · apply splitInteger p (36) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch3), (weight 5 zc), (weight 4 hphys), surplus
              · apply splitInteger dd (121) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 zc), surplus
                · apply splitInteger c (-1) <;> intro branch8
                  · cutSum branch8, zc
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 8 branch2), (weight 4 hphys), surplus
        · apply splitInteger p (36) <;> intro branch4
          · apply splitInteger vertices (49) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 zc), (weight 4 hphys), surplus
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 zc), surplus
              · apply splitInteger c (0) <;> intro branch7
                · apply splitInteger p (35) <;> intro branch8
                  · cutSum (weight 3 branch8), (weight 4 branch7), (weight 6 branch6), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hm9, hcd
                  · apply splitInteger c (-1) <;> intro branch9
                    · cutSum branch9, zc
                    · apply splitInteger vertices (50) <;> intro branch10
                      · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                      · cutSum (weight 4 branch10), (weight 5 branch8), (weight 4 branch7), (weight 2 branch6), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, hcd
                · apply splitInteger vertices (50) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 5 branch7), (weight 8 branch4), (weight 4 hphys), surplus
                  · apply splitInteger p (35) <;> intro branch9
                    · cutSum (weight 6 branch9), (weight 7 branch7), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
                    · cutSum (weight 10 branch9), (weight 8 branch8), (weight 3 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 2 hcd), surplus
          · apply splitInteger c (0) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 9 branch4), (weight 4 branch3), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), surplus
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch5, hgl
                · apply splitInteger vertices (49) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                  · cutSum (weight 4 branch8), (weight 2 branch6), (weight 5 branch4), (weight 4 branch1), (weight 2 hc4), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, hcd
      · apply splitInteger vertices (46) <;> intro branch3
        · cutSum (weight 2 branch3), branch2, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hphys), (weight 2 hqfinal), surplus
        · apply splitInteger dd (122) <;> intro branch4
          · cutSum (weight 16 branch4), (weight 20 branch3), (weight 45 branch2), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
          · cutSum (weight 2 branch4), (weight 5 branch2), (weight 5 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqfinal)
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger p (37) <;> intro branch4
          · apply splitInteger vertices (49) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 branch1), (weight 4 hphys), surplus
            · apply splitInteger p (36) <;> intro branch6
              · cutSum (weight 6 branch6), (weight 7 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
              · cutSum (weight 19 branch6), (weight 12 branch5), (weight 3 branch3), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hv4), (weight 4 hvc9), (weight 2 hqov), (weight 2 hcd), surplus
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch1), surplus
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch1, hgl
              · apply splitInteger m4 (15) <;> intro branch7
                · apply splitInteger vertices (48) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                  · cutSum (weight 20 branch8), (weight 10 branch7), (weight 2 branch5), (weight 25 branch4), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hv4), (weight 5 hvc9), (weight 10 hqfinal), (weight 5 hcd), (weight 2 surplus)
                · cutSum (weight 4 branch7), (weight 12 branch5), (weight 3 branch4), (weight 12 branch3), (weight 6 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 2 hqov)
        · cutSum (weight 12 branch3), (weight 5 branch0), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
  · cutSum (weight 15 branch0), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case31000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger n0 (46) <;> intro branch2
      · cutSum (weight 2 branch2), (weight 8 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqa), (weight 4 hp1), large
      · apply splitInteger m4 (7) <;> intro branch3
        · cutSum (weight 2 branch3), (weight 3 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl4, (weight 2 hqa), (weight 4 hp1), large
        · apply splitInteger p (39) <;> intro branch4
          · apply splitInteger q1 (35) <;> intro branch5
            · cutSum (weight 2 branch5), hreserve1, (weight 2 zd), large
            · apply splitInteger p (38) <;> intro branch6
              · cutSum branch6, large
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (42) <;> intro branch8
                  · cutSum branch8, (weight 2 branch4), hphys, hp1
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))
                    · cutSum branch9, (weight 4 branch6), branch5, branch2, branch1, hc4, he, hr9, hreserve0, hcap, hv4, hqa
          · cutSum (weight 9 branch4), (weight 2 branch3), (weight 2 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 4 zd), (weight 2 hqa)
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 20 branch4), (weight 5 branch1), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch1), hgl, (weight 4 hI)
            · cutSum (weight 2 branch5), (weight 5 branch3), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (193) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger m4 (10) <;> intro branch6
              · apply splitInteger t0 (194) <;> intro branch7
                · cutSum (weight 6 branch7), (weight 6 branch6), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                · apply splitInteger p (39) <;> intro branch8
                  · apply splitInteger n1 (30) <;> intro branch9
                    · apply splitInteger n0 (45) <;> intro branch10
                      · apply splitInteger m4 (8) <;> intro branch11
                        · cutSum (weight 8 branch11), (weight 8 branch10), branch4, (weight 16 branch3), (weight 21 branch0), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hr9), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hl4), (weight 8 hqa), outside
                        · apply splitInteger d (0) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch10), (weight 4 branch8), (weight 2 branch6), branch4, branch3, hI, hl4
                          · apply splitInteger m4 (9) <;> intro branch13
                            · apply splitInteger t0 (195) <;> intro branch14
                              · cutSum (weight 6 branch14), (weight 6 branch13), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                              · apply splitInteger d (1) <;> intro branch15
                                · cutSum (weight 2 branch15), (weight 2 branch13), (weight 2 branch10), (weight 4 branch8), branch4, branch3, hI, hl4
                                · cutSum (weight 8 branch15), (weight 8 branch14), (weight 8 branch11), (weight 3 branch4), (weight 7 branch0), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hr9), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hqa), (weight 3 outside)
                            · apply splitInteger q1 (36) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch12), hreserve1, large
                              · cutSum (weight 2 branch14), (weight 2 branch13), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                      · apply splitInteger p (38) <;> intro branch11
                        · cutSum branch11, large
                        · apply splitInteger vertices (44) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                          · cutSum (weight 12 branch12), (weight 11 branch11), (weight 6 branch10), (weight 6 branch9), (weight 4 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hv4), (weight 6 hv9), (weight 6 hqa), (weight 4 outside)
                    · apply splitInteger t0 (195) <;> intro branch10
                      · apply splitInteger m4 (9) <;> intro branch11
                        · cutSum (weight 6 branch11), (weight 6 branch10), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                        · apply splitInteger q1 (35) <;> intro branch12
                          · cutSum (weight 2 branch12), hreserve1, (weight 2 zd), large
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch9), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                      · apply splitInteger m4 (8) <;> intro branch11
                        · apply splitInteger t0 (196) <;> intro branch12
                          · cutSum (weight 6 branch12), (weight 6 branch11), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                          · cutSum (weight 12 branch12), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
                        · apply splitInteger d (0) <;> intro branch12
                          · apply splitInteger q1 (35) <;> intro branch13
                            · cutSum (weight 2 branch13), hreserve1, (weight 2 zd), large
                            · apply splitInteger n0 (46) <;> intro branch14
                              · cutSum (weight 4 branch14), (weight 2 branch13), (weight 4 branch12), (weight 2 branch10), (weight 2 branch9), (weight 6 branch8), (weight 4 branch4), (weight 2 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hcap), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                              · apply splitInteger p (38) <;> intro branch15
                                · cutSum branch15, large
                                · apply splitInteger vertices (44) <;> intro branch16
                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                                  · cutSum (weight 9 branch16), branch14, (weight 9 branch13), (weight 8 branch12), (weight 8 branch10), (weight 3 branch4), (weight 9 hc4), (weight 9 he), (weight 9 hr9), hreserve0, (weight 9 hcap), (weight 9 hv4), (weight 9 hqa), (weight 3 outside)
                          · cutSum (weight 6 branch12), (weight 6 branch11), (weight 6 branch10), (weight 6 branch9), (weight 2 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hr9), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hqa), (weight 2 outside), large
                  · cutSum (weight 5 branch8), (weight 2 branch4), (weight 2 branch2), (weight 3 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
              · apply splitInteger t0 (194) <;> intro branch7
                · apply splitInteger q1 (35) <;> intro branch8
                  · cutSum (weight 2 branch8), hreserve1, (weight 2 zd), large
                  · cutSum (weight 2 branch8), (weight 2 branch6), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                · cutSum (weight 8 branch7), (weight 8 branch6), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · apply splitInteger p (40) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 5 branch0), hgl, (weight 4 hI), (weight 4 hphys)
              · cutSum (weight 10 branch6), (weight 5 branch4), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                    · apply splitInteger vertices (44) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · apply splitInteger vertices (41) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), (weight 8 branch1), hgl, (weight 4 hI), (weight 4 hphys)
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), hgl, (weight 4 hI)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger t0 (196) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 4 branch8), (weight 7 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                    · apply splitInteger m4 (10) <;> intro branch10
                      · apply splitInteger t0 (197) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 2 branch7), (weight 2 branch5), branch2, (weight 2 hreserve0), hl4
                        · cutSum (weight 4 branch11), (weight 3 branch7), branch6, (weight 4 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 3 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) (hcopyR9 : 0 ≤ 3*c+n0+t0+2*p+2*r9-2*dd-140) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (38) <;> intro branch0
  · apply splitInteger c (4) <;> intro branch1
    · apply splitInteger p (35) <;> intro branch2
      · apply splitInteger vertices (51) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · cutSum (weight 4 branch4), (weight 10 branch3), (weight 5 branch2), (weight 10 hc4), (weight 10 he), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hv4), (weight 10 hqa), (weight 10 hcc), (weight 4 surplus)
      · apply splitInteger vertices (49) <;> intro branch3
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger vertices (46) <;> intro branch5
            · apply splitInteger c (0) <;> intro branch6
              · apply splitInteger p (37) <;> intro branch7
                · cutSum (weight 8 branch7), (weight 4 branch5), (weight 5 zc), (weight 4 hphys), surplus
                · apply splitInteger vertices (45) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
                  · cutSum (weight 4 branch8), (weight 10 branch7), (weight 5 branch6), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
              · cutSum (weight 5 branch6), (weight 4 branch5), (weight 8 branch0), (weight 4 hphys), surplus
            · apply splitInteger p (37) <;> intro branch6
              · apply splitInteger vertices (47) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 8 branch6), (weight 5 zc), (weight 4 hphys), surplus
                · apply splitInteger p (36) <;> intro branch8
                  · cutSum (weight 8 branch8), (weight 4 branch3), (weight 5 zc), (weight 4 hphys), surplus
                  · apply splitInteger dd (121) <;> intro branch9
                    · cutSum (weight 4 branch9), (weight 5 zc), surplus
                    · apply splitInteger c (0) <;> intro branch10
                      · cutSum (weight 5 branch10), (weight 4 branch9), branch8, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
                      · apply splitInteger vertices (48) <;> intro branch11
                        · cutSum (weight 4 branch11), (weight 5 branch10), (weight 8 branch6), (weight 4 hphys), surplus
                        · apply splitInteger dd (122) <;> intro branch12
                          · cutSum (weight 4 branch12), (weight 5 branch10), surplus
                          · apply splitInteger g (0) <;> intro branch13
                            · cutSum (weight 4 branch13), branch10, hgl
                            · apply splitInteger m4 (13) <;> intro branch14
                              · apply splitInteger t0 (190) <;> intro branch15
                                · cutSum (weight 2 branch15), (weight 2 branch14), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                · apply splitInteger m4 (12) <;> intro branch16
                                  · apply splitInteger n1 (31) <;> intro branch17
                                    · apply splitInteger t0 (191) <;> intro branch18
                                      · cutSum (weight 2 branch18), (weight 2 branch16), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                      · apply splitInteger m4 (11) <;> intro branch19
                                        · apply splitInteger t0 (192) <;> intro branch20
                                          · cutSum (weight 2 branch20), (weight 2 branch19), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                          · apply splitInteger m4 (10) <;> intro branch21
                                            · apply splitInteger t0 (193) <;> intro branch22
                                              · cutSum (weight 2 branch22), (weight 2 branch21), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                              · apply splitInteger m4 (9) <;> intro branch23
                                                · apply splitInteger t0 (194) <;> intro branch24
                                                  · cutSum (weight 6 branch24), (weight 8 branch23), (weight 2 branch17), (weight 8 branch12), (weight 3 branch4), (weight 4 hreserve0), (weight 2 hf4), hl4, (weight 2 hcopyR4)
                                                  · cutSum (weight 4 branch24), (weight 3 branch12), branch11, (weight 4 branch4), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                                                · cutSum (weight 4 branch23), (weight 4 branch22), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                            · cutSum (weight 4 branch21), (weight 4 branch20), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                        · cutSum (weight 4 branch19), (weight 4 branch18), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                    · apply splitInteger m4 (11) <;> intro branch18
                                      · apply splitInteger n1 (32) <;> intro branch19
                                        · apply splitInteger t0 (192) <;> intro branch20
                                          · cutSum (weight 2 branch20), (weight 2 branch18), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                          · apply splitInteger m4 (10) <;> intro branch21
                                            · apply splitInteger t0 (193) <;> intro branch22
                                              · cutSum (weight 2 branch22), (weight 2 branch21), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                              · apply splitInteger m4 (9) <;> intro branch23
                                                · apply splitInteger t0 (194) <;> intro branch24
                                                  · cutSum (weight 2 branch24), (weight 2 branch23), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                                  · cutSum (weight 4 branch24), (weight 3 branch12), branch11, (weight 4 branch4), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                                                · cutSum (weight 4 branch23), (weight 4 branch22), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                            · cutSum (weight 4 branch21), (weight 4 branch20), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                        · apply splitInteger m4 (10) <;> intro branch20
                                          · apply splitInteger n1 (33) <;> intro branch21
                                            · apply splitInteger t0 (193) <;> intro branch22
                                              · cutSum (weight 2 branch22), (weight 2 branch20), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                              · apply splitInteger m4 (9) <;> intro branch23
                                                · apply splitInteger t0 (194) <;> intro branch24
                                                  · cutSum (weight 2 branch24), (weight 2 branch23), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                                  · cutSum (weight 4 branch24), (weight 3 branch12), branch11, (weight 4 branch4), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                                                · cutSum (weight 4 branch23), (weight 4 branch22), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                            · apply splitInteger m4 (9) <;> intro branch22
                                              · apply splitInteger t0 (194) <;> intro branch23
                                                · cutSum (weight 2 branch23), (weight 2 branch22), (weight 2 branch12), (weight 2 branch8), branch4, (weight 2 hreserve0), hl4
                                                · cutSum (weight 4 branch23), (weight 3 branch12), branch11, (weight 4 branch4), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                                              · cutSum (weight 2 branch22), (weight 2 branch21), (weight 4 branch12), branch8, (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                                          · cutSum (weight 2 branch20), (weight 2 branch19), (weight 4 branch12), branch8, (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                                      · cutSum (weight 2 branch18), (weight 2 branch17), (weight 4 branch12), branch8, (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                                  · cutSum (weight 4 branch16), (weight 4 branch15), (weight 3 branch12), branch11, (weight 8 branch4), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                              · cutSum (weight 2 branch14), (weight 4 branch12), branch8, (weight 6 branch4), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 2 branch7), (weight 5 branch6), (weight 2 branch5), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa), surplus
                · cutSum (weight 4 branch7), branch6, (weight 5 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
          · apply splitInteger vertices (47) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch0), (weight 4 hphys), surplus
            · apply splitInteger p (37) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 5 branch4), (weight 4 branch3), (weight 4 hphys), surplus
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch4, hgl
                · apply splitInteger c (2) <;> intro branch8
                  · apply splitInteger dd (123) <;> intro branch9
                    · cutSum (weight 4 branch9), (weight 5 branch4), surplus
                    · apply splitInteger vertices (48) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 5 branch8), (weight 5 branch6), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
                  · apply splitInteger n1 (31) <;> intro branch9
                    · apply splitInteger m4 (11) <;> intro branch10
                      · apply splitInteger n4 (25) <;> intro branch11
                        · apply splitInteger t0 (194) <;> intro branch12
                          · cutSum (weight 4 branch12), (weight 4 branch10), (weight 3 branch8), (weight 4 branch6), (weight 4 hreserve0), (weight 2 hl4), surplus
                          · apply splitInteger n0 (45) <;> intro branch13
                            · apply splitInteger n1 (30) <;> intro branch14
                              · apply splitInteger n0 (44) <;> intro branch15
                                · apply splitInteger n1 (29) <;> intro branch16
                                  · apply splitInteger n0 (43) <;> intro branch17
                                    · apply splitInteger n1 (28) <;> intro branch18
                                      · apply splitInteger n0 (42) <;> intro branch19
                                        · cutSum (weight 2 branch19), (weight 2 branch12), (weight 2 branch3), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), hl4, (weight 2 hphys), (weight 2 hqa), surplus
                                        · apply splitInteger c (3) <;> intro branch20
                                          · apply splitInteger vertices (48) <;> intro branch21
                                            · cutSum (weight 4 branch21), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                                          · cutSum (weight 5 branch20), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                                      · cutSum (weight 10 branch18), (weight 10 branch17), (weight 10 branch12), (weight 2 branch3), (weight 9 branch0), (weight 10 hc4), (weight 10 he), (weight 10 hr9), (weight 5 hreserve1), (weight 10 hcap), (weight 5 hl4), (weight 2 hphys), (weight 10 hqa), (weight 3 surplus)
                                    · apply splitInteger c (3) <;> intro branch18
                                      · apply splitInteger vertices (48) <;> intro branch19
                                        · cutSum (weight 4 branch19), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                                      · cutSum (weight 5 branch18), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                                  · cutSum (weight 10 branch16), (weight 10 branch15), (weight 10 branch12), (weight 2 branch3), (weight 9 branch0), (weight 10 hc4), (weight 10 he), (weight 10 hr9), (weight 5 hreserve1), (weight 10 hcap), (weight 5 hl4), (weight 2 hphys), (weight 10 hqa), (weight 3 surplus)
                                · apply splitInteger c (3) <;> intro branch16
                                  · apply splitInteger vertices (48) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                                  · cutSum (weight 5 branch16), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                              · cutSum (weight 10 branch14), (weight 10 branch13), (weight 10 branch12), (weight 2 branch3), (weight 9 branch0), (weight 10 hc4), (weight 10 he), (weight 10 hr9), (weight 5 hreserve1), (weight 10 hcap), (weight 5 hl4), (weight 2 hphys), (weight 10 hqa), (weight 3 surplus)
                            · apply splitInteger c (3) <;> intro branch14
                              · apply splitInteger vertices (48) <;> intro branch15
                                · cutSum (weight 4 branch15), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                              · cutSum (weight 5 branch14), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                        · cutSum (weight 2 branch11), (weight 2 branch8), branch6, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), surplus
                      · apply splitInteger t0 (193) <;> intro branch11
                        · apply splitInteger c (3) <;> intro branch12
                          · apply splitInteger vertices (48) <;> intro branch13
                            · cutSum (weight 4 branch13), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                          · cutSum (weight 5 branch12), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                        · apply splitInteger c (3) <;> intro branch12
                          · apply splitInteger vertices (48) <;> intro branch13
                            · cutSum (weight 4 branch13), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                          · cutSum (weight 5 branch12), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                    · apply splitInteger t0 (194) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 4 branch9), (weight 5 branch8), (weight 6 branch6), (weight 4 hc4), (weight 4 he), (weight 8 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hm9), (weight 2 hl4), (weight 4 hqa), (weight 3 surplus)
                      · apply splitInteger m4 (10) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch8), branch6, (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl4, (weight 2 hqa), surplus
                        · apply splitInteger c (3) <;> intro branch12
                          · apply splitInteger vertices (48) <;> intro branch13
                            · cutSum (weight 4 branch13), (weight 5 branch8), (weight 8 branch0), (weight 4 hphys), surplus
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                          · cutSum (weight 5 branch12), (weight 4 branch3), (weight 8 branch0), (weight 4 hphys), surplus
        · apply splitInteger c (0) <;> intro branch4
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger p (36) <;> intro branch6
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (50) <;> intro branch8
                  · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                  · cutSum (weight 2 branch8), (weight 2 branch5), (weight 5 branch4), (weight 5 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
              · cutSum (weight 5 branch6), (weight 2 branch5), (weight 5 branch4), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), surplus
            · apply splitInteger p (36) <;> intro branch6
              · apply splitInteger c (1) <;> intro branch7
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger m4 (13) <;> intro branch9
                    · apply splitInteger n0 (45) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 7 branch7), (weight 5 branch6), (weight 6 branch5), (weight 2 hc1), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl4, (weight 2 hqa), (weight 2 hcc)
                      · apply splitInteger n1 (30) <;> intro branch11
                        · apply splitInteger vertices (50) <;> intro branch12
                          · cutSum branch12, (weight 2 branch6), branch5, hphys
                          · apply splitInteger vertices (51) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                            · cutSum (weight 4 branch13), (weight 2 branch11), (weight 2 branch10), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqa)
                        · apply splitInteger m4 (12) <;> intro branch12
                          · apply splitInteger n0 (46) <;> intro branch13
                            · cutSum (weight 2 branch13), (weight 2 branch11), (weight 5 branch7), (weight 5 branch6), (weight 6 branch5), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl4, (weight 2 hqa), (weight 2 hcc)
                            · apply splitInteger n1 (31) <;> intro branch14
                              · apply splitInteger vertices (50) <;> intro branch15
                                · cutSum branch15, (weight 2 branch6), branch5, hphys
                                · apply splitInteger vertices (51) <;> intro branch16
                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                  · cutSum (weight 4 branch16), (weight 2 branch14), (weight 2 branch13), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqa)
                              · apply splitInteger m4 (11) <;> intro branch15
                                · apply splitInteger n0 (47) <;> intro branch16
                                  · cutSum (weight 2 branch16), (weight 2 branch14), (weight 5 branch7), (weight 5 branch6), (weight 6 branch5), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqa), (weight 2 hca)
                                  · apply splitInteger n1 (32) <;> intro branch17
                                    · apply splitInteger vertices (50) <;> intro branch18
                                      · cutSum branch18, (weight 2 branch6), branch5, hphys
                                      · apply splitInteger vertices (51) <;> intro branch19
                                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                        · cutSum (weight 4 branch19), (weight 2 branch17), (weight 2 branch16), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqa)
                                    · apply splitInteger m4 (10) <;> intro branch18
                                      · apply splitInteger n1 (33) <;> intro branch19
                                        · apply splitInteger n0 (48) <;> intro branch20
                                          · cutSum (weight 2 branch20), (weight 2 branch17), (weight 5 branch7), (weight 5 branch6), (weight 6 branch5), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl4, (weight 2 hqa), (weight 2 hcc)
                                          · apply splitInteger vertices (50) <;> intro branch21
                                            · cutSum branch21, (weight 2 branch6), branch5, hphys
                                            · apply splitInteger vertices (51) <;> intro branch22
                                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                              · cutSum (weight 4 branch22), (weight 2 branch20), (weight 2 branch19), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqa)
                                        · apply splitInteger m4 (9) <;> intro branch20
                                          · apply splitInteger n1 (34) <;> intro branch21
                                            · apply splitInteger n0 (49) <;> intro branch22
                                              · cutSum (weight 2 branch22), (weight 2 branch19), (weight 5 branch7), (weight 5 branch6), (weight 6 branch5), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl4, (weight 2 hqa), (weight 2 hcc)
                                              · apply splitInteger vertices (50) <;> intro branch23
                                                · cutSum branch23, (weight 2 branch6), branch5, hphys
                                                · apply splitInteger vertices (51) <;> intro branch24
                                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                                  · cutSum (weight 4 branch24), (weight 2 branch22), (weight 2 branch21), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqa)
                                            · apply splitInteger vertices (50) <;> intro branch22
                                              · cutSum branch22, (weight 2 branch6), branch5, hphys
                                              · apply splitInteger vertices (51) <;> intro branch23
                                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                                · cutSum (weight 4 branch23), (weight 2 branch21), (weight 2 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc4), (weight 2 hqa)
                                          · apply splitInteger vertices (50) <;> intro branch21
                                            · cutSum branch21, (weight 2 branch6), branch5, hphys
                                            · apply splitInteger vertices (51) <;> intro branch22
                                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                              · cutSum (weight 4 branch22), (weight 2 branch20), (weight 2 branch19), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqa)
                                      · apply splitInteger vertices (50) <;> intro branch19
                                        · cutSum branch19, (weight 2 branch6), branch5, hphys
                                        · apply splitInteger vertices (51) <;> intro branch20
                                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                          · cutSum (weight 4 branch20), (weight 2 branch18), (weight 2 branch17), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqa)
                                · apply splitInteger vertices (50) <;> intro branch16
                                  · cutSum branch16, (weight 2 branch6), branch5, hphys
                                  · apply splitInteger vertices (51) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                                    · cutSum (weight 4 branch17), (weight 2 branch15), (weight 2 branch14), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqa)
                          · apply splitInteger vertices (50) <;> intro branch13
                            · cutSum branch13, (weight 2 branch6), branch5, hphys
                            · apply splitInteger vertices (51) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                              · cutSum (weight 4 branch14), (weight 2 branch12), (weight 2 branch11), (weight 4 branch7), (weight 9 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqa)
                    · apply splitInteger vertices (50) <;> intro branch10
                      · cutSum branch10, (weight 2 branch6), branch5, hphys
                      · apply splitInteger vertices (51) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                        · cutSum (weight 4 branch11), (weight 2 branch9), (weight 6 branch7), (weight 9 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqa)
                · cutSum (weight 7 branch7), (weight 10 branch6), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqa), (weight 4 hcc), (weight 3 surplus)
              · apply splitInteger c (2) <;> intro branch7
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger n4 (26) <;> intro branch9
                    · apply splitInteger dd (123) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 5 branch9), (weight 5 hc4), surplus
                      · apply splitInteger m4 (14) <;> intro branch11
                        · apply splitInteger p (37) <;> intro branch12
                          · apply splitInteger m4 (11) <;> intro branch13
                            · apply splitInteger n1 (29) <;> intro branch14
                              · apply splitInteger t0 (193) <;> intro branch15
                                · cutSum (weight 4 branch15), (weight 2 branch14), (weight 6 branch13), (weight 5 branch10), (weight 2 branch7), branch3, (weight 2 hreserve0), hf4, (weight 2 hcopyR4), hv4
                                · cutSum (weight 8 branch15), (weight 8 branch14), (weight 38 branch10), (weight 56 branch7), (weight 10 branch3), (weight 24 hc4), (weight 24 he), (weight 8 hreserve0), (weight 12 hreserve1), (weight 24 hcap), (weight 22 hf9), (weight 7 hcopyR4), hcopyR9, (weight 10 hv4), (weight 24 hqa)
                              · apply splitInteger m4 (10) <;> intro branch15
                                · apply splitInteger t0 (194) <;> intro branch16
                                  · apply splitInteger n1 (33) <;> intro branch17
                                    · apply splitInteger c (1) <;> intro branch18
                                      · cutSum branch18, branch9, hc4
                                      · apply splitInteger vertices (50) <;> intro branch19
                                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                        · cutSum (weight 2 branch19), (weight 2 branch10), (weight 5 branch7), (weight 5 branch6), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
                                    · cutSum (weight 2 branch17), (weight 4 branch10), (weight 2 branch7), branch6, (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm4), (weight 2 hqa)
                                  · cutSum (weight 4 branch16), (weight 3 branch10), (weight 4 branch7), branch3, (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                                · apply splitInteger n1 (32) <;> intro branch16
                                  · apply splitInteger c (1) <;> intro branch17
                                    · cutSum branch17, branch9, hc4
                                    · apply splitInteger vertices (50) <;> intro branch18
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                      · cutSum (weight 2 branch18), (weight 2 branch10), (weight 5 branch7), (weight 5 branch6), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
                                  · cutSum (weight 2 branch16), (weight 2 branch15), (weight 4 branch10), (weight 4 branch7), branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                            · apply splitInteger m4 (12) <;> intro branch14
                              · apply splitInteger n1 (31) <;> intro branch15
                                · apply splitInteger c (1) <;> intro branch16
                                  · cutSum branch16, branch9, hc4
                                  · apply splitInteger vertices (50) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                    · cutSum (weight 2 branch17), (weight 2 branch10), (weight 5 branch7), (weight 5 branch6), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
                                · cutSum (weight 2 branch15), (weight 2 branch13), (weight 4 branch10), (weight 4 branch7), branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                              · apply splitInteger n0 (43) <;> intro branch15
                                · cutSum (weight 2 branch15), (weight 4 branch10), (weight 8 branch7), branch6, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqa)
                                · apply splitInteger t0 (190) <;> intro branch16
                                  · apply splitInteger q1 (37) <;> intro branch17
                                    · cutSum (weight 8 branch17), (weight 8 branch16), (weight 8 branch11), (weight 14 branch10), (weight 2 branch3), (weight 8 hreserve0), (weight 4 hreserve1), (weight 7 hm4), hvc4
                                    · apply splitInteger c (1) <;> intro branch18
                                      · cutSum branch18, branch9, hc4
                                      · apply splitInteger vertices (50) <;> intro branch19
                                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                        · cutSum (weight 2 branch19), (weight 2 branch16), branch15, branch11, (weight 6 branch6), (weight 2 hreserve0), hvc4
                                  · apply splitInteger n1 (30) <;> intro branch17
                                    · apply splitInteger t0 (191) <;> intro branch18
                                      · apply splitInteger c (1) <;> intro branch19
                                        · cutSum branch19, branch9, hc4
                                        · apply splitInteger vertices (50) <;> intro branch20
                                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                          · cutSum (weight 6 branch20), (weight 2 branch18), (weight 2 branch15), (weight 4 branch7), (weight 15 branch6), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hvc9), (weight 2 hqa)
                                      · cutSum (weight 4 branch18), (weight 4 branch14), (weight 3 branch10), (weight 8 branch7), branch3, (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqa)
                                    · cutSum (weight 2 branch17), (weight 2 branch14), (weight 4 branch10), (weight 4 branch7), branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                          · cutSum (weight 10 branch12), (weight 5 branch7), (weight 4 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
                        · cutSum (weight 2 branch11), (weight 4 branch10), (weight 6 branch7), branch6, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa)
                    · cutSum (weight 4 branch9), branch7, (weight 10 branch6), (weight 4 branch3), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
                · apply splitInteger p (37) <;> intro branch8
                  · apply splitInteger g (0) <;> intro branch9
                    · cutSum (weight 4 branch9), branch7, hgl
                    · apply splitInteger t0 (194) <;> intro branch10
                      · apply splitInteger m4 (11) <;> intro branch11
                        · apply splitInteger n1 (32) <;> intro branch12
                          · apply splitInteger c (3) <;> intro branch13
                            · apply splitInteger vertices (50) <;> intro branch14
                              · cutSum (weight 4 branch14), (weight 8 branch8), (weight 5 branch7), (weight 4 hphys), surplus
                              · apply splitInteger vertices (51) <;> intro branch15
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                · cutSum (weight 22 branch15), (weight 4 branch7), (weight 20 hc4), (weight 20 he), (weight 2 hreserve0), (weight 10 hreserve1), (weight 20 hcap), hcopyR9, (weight 20 hv4), hvc9, (weight 20 hqa), (weight 17 hcc), (weight 9 surplus)
                            · cutSum (weight 5 branch13), (weight 2 branch11), (weight 2 branch10), (weight 4 branch8), (weight 2 hca), surplus
                          · cutSum (weight 2 branch12), (weight 3 branch7), branch6, (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm4), (weight 2 hqa), surplus
                        · apply splitInteger d (5) <;> intro branch12
                          · apply splitInteger m4 (14) <;> intro branch13
                            · apply splitInteger n1 (29) <;> intro branch14
                              · apply splitInteger c (3) <;> intro branch15
                                · apply splitInteger vertices (50) <;> intro branch16
                                  · cutSum (weight 4 branch16), (weight 8 branch8), (weight 5 branch7), (weight 4 hphys), surplus
                                  · apply splitInteger vertices (51) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                    · cutSum (weight 6 branch17), (weight 4 branch15), (weight 2 branch12), (weight 9 branch6), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hvc9), (weight 2 hqa)
                                · cutSum (weight 7 branch15), (weight 10 branch8), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf9), (weight 4 hqa), (weight 4 hca), (weight 3 surplus)
                              · apply splitInteger q1 (38) <;> intro branch15
                                · apply splitInteger n1 (31) <;> intro branch16
                                  · apply splitInteger m4 (12) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 4 branch16), (weight 4 branch15), (weight 6 branch8), (weight 5 branch7), (weight 2 hreserve1), (weight 4 hf4), surplus
                                    · apply splitInteger n1 (30) <;> intro branch18
                                      · apply splitInteger m4 (13) <;> intro branch19
                                        · cutSum (weight 4 branch19), (weight 4 branch18), (weight 4 branch15), (weight 6 branch8), (weight 5 branch7), (weight 2 hreserve1), (weight 4 hf4), surplus
                                        · cutSum (weight 2 branch19), (weight 2 branch14), branch7, branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa), surplus
                                      · cutSum (weight 2 branch18), (weight 2 branch17), branch7, branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa), surplus
                                  · cutSum (weight 2 branch16), (weight 2 branch11), branch7, branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa), surplus
                                · apply splitInteger c (3) <;> intro branch16
                                  · apply splitInteger vertices (50) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 8 branch8), (weight 5 branch7), (weight 4 hphys), surplus
                                    · apply splitInteger vertices (51) <;> intro branch18
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                      · cutSum (weight 6 branch18), (weight 4 branch16), (weight 2 branch12), (weight 9 branch6), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hvc9), (weight 2 hqa)
                                  · cutSum (weight 7 branch16), (weight 10 branch8), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqa), (weight 4 hcc), (weight 3 surplus)
                            · apply splitInteger d (4) <;> intro branch14
                              · apply splitInteger m4 (15) <;> intro branch15
                                · apply splitInteger n1 (28) <;> intro branch16
                                  · apply splitInteger q1 (38) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 4 branch16), (weight 4 branch15), (weight 6 branch8), (weight 5 branch7), (weight 2 hreserve1), (weight 4 hf4), surplus
                                    · apply splitInteger c (3) <;> intro branch18
                                      · apply splitInteger vertices (50) <;> intro branch19
                                        · cutSum (weight 4 branch19), (weight 8 branch8), (weight 5 branch7), (weight 4 hphys), surplus
                                        · apply splitInteger vertices (51) <;> intro branch20
                                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                          · cutSum branch20, branch16, branch15, branch14, hv4
                                      · cutSum (weight 5 branch18), (weight 4 branch16), (weight 4 branch15), (weight 4 branch14), (weight 8 branch8), (weight 4 hf4), surplus
                                  · cutSum (weight 2 branch16), (weight 2 branch13), branch7, branch6, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa), surplus
                                · cutSum (weight 14 branch15), (weight 3 branch8), (weight 14 hc1), (weight 18 hc4), (weight 18 he), (weight 14 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 4 hf9), (weight 14 hm9), (weight 18 hqa), (weight 4 hca), (weight 10 surplus)
                              · cutSum (weight 14 branch14), (weight 14 branch13), (weight 17 branch8), (weight 14 hc1), (weight 18 hc4), (weight 18 he), (weight 9 hreserve1), (weight 18 hcap), (weight 4 hf4), (weight 18 hqa), (weight 18 hcc), (weight 10 surplus)
                          · apply splitInteger m4 (13) <;> intro branch13
                            · apply splitInteger n1 (29) <;> intro branch14
                              · apply splitInteger c (3) <;> intro branch15
                                · apply splitInteger q1 (40) <;> intro branch16
                                  · cutSum (weight 2 branch16), (weight 2 branch12), branch6, hreserve1
                                  · apply splitInteger vertices (50) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 8 branch8), (weight 5 branch7), (weight 4 hphys), surplus
                                    · apply splitInteger vertices (51) <;> intro branch18
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                      · cutSum (weight 7 branch18), branch16, branch6, (weight 7 hc4), (weight 7 he), hreserve0, (weight 3 hreserve1), (weight 7 hcap), hcopyR9, (weight 7 hv4), (weight 7 hqa), (weight 5 hcc), (weight 3 surplus)
                                · cutSum (weight 7 branch15), (weight 10 branch8), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf9), (weight 4 hqa), (weight 4 hca), (weight 3 surplus)
                              · cutSum (weight 20 branch14), (weight 22 branch12), (weight 20 branch11), (weight 3 branch7), (weight 20 hc4), (weight 20 he), (weight 2 hreserve0), (weight 10 hreserve1), (weight 20 hcap), (weight 2 hcopyR9), (weight 20 hqa), (weight 16 hcc), (weight 9 surplus)
                            · cutSum (weight 14 branch13), (weight 14 branch12), (weight 17 branch8), (weight 14 hc1), (weight 18 hc4), (weight 18 he), (weight 9 hreserve1), (weight 18 hcap), (weight 4 hf4), (weight 18 hqa), (weight 18 hcc), (weight 10 surplus)
                      · cutSum (weight 4 branch10), (weight 2 branch8), branch7, (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqa), surplus
                  · apply splitInteger c (3) <;> intro branch9
                    · cutSum (weight 5 branch9), (weight 10 branch8), (weight 4 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
                    · apply splitInteger vertices (50) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 5 branch9), (weight 8 branch0), (weight 4 hphys), surplus
                      · cutSum (weight 4 branch10), (weight 10 branch8), (weight 5 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
    · cutSum (weight 7 branch1), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqa), (weight 4 hcc), (weight 3 surplus)
  · apply splitInteger vertices (48) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger vertices (43) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
          · apply splitInteger vertices (44) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
            · apply splitInteger c (1) <;> intro branch6
              · cutSum (weight 5 branch6), (weight 4 branch5), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
              · apply splitInteger vertices (45) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch6), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
                · apply splitInteger c (2) <;> intro branch8
                  · cutSum (weight 5 branch8), (weight 4 branch7), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
                  · apply splitInteger g (0) <;> intro branch9
                    · cutSum (weight 4 branch9), branch8, hgl
                    · apply splitInteger m4 (14) <;> intro branch10
                      · apply splitInteger t0 (192) <;> intro branch11
                        · cutSum (weight 4 branch11), (weight 4 branch10), (weight 3 branch8), (weight 4 branch0), (weight 4 hreserve0), (weight 2 hl4), surplus
                        · apply splitInteger t0 (195) <;> intro branch12
                          · apply splitInteger m4 (11) <;> intro branch13
                            · cutSum (weight 4 branch13), (weight 4 branch12), (weight 3 branch8), (weight 4 branch0), (weight 4 hreserve0), (weight 2 hl4), surplus
                            · apply splitInteger m4 (13) <;> intro branch14
                              · apply splitInteger t0 (193) <;> intro branch15
                                · cutSum (weight 4 branch15), (weight 4 branch14), (weight 3 branch8), (weight 4 branch0), (weight 4 hreserve0), (weight 2 hl4), surplus
                                · apply splitInteger t0 (194) <;> intro branch16
                                  · apply splitInteger m4 (12) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 4 branch16), (weight 3 branch8), (weight 4 branch0), (weight 4 hreserve0), (weight 2 hl4), surplus
                                    · cutSum (weight 4 branch17), (weight 4 branch15), (weight 3 branch2), (weight 8 hc4), (weight 8 he), (weight 4 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 4 hf4), (weight 4 hf9), (weight 2 hl9), (weight 8 hqa), (weight 3 surplus)
                                  · cutSum (weight 4 branch16), (weight 4 branch13), (weight 3 branch2), (weight 8 hc4), (weight 8 he), (weight 4 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 4 hf4), (weight 4 hf9), (weight 2 hl9), (weight 8 hqa), (weight 3 surplus)
                              · cutSum (weight 4 branch14), (weight 4 branch11), (weight 3 branch2), (weight 8 hc4), (weight 8 he), (weight 4 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 4 hf4), (weight 4 hf9), (weight 2 hl9), (weight 8 hqa), (weight 3 surplus)
                          · cutSum (weight 4 branch12), branch8, (weight 8 hc4), (weight 8 he), (weight 4 hr9), (weight 4 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hf4), (weight 2 hl9), (weight 8 hqa), (weight 3 surplus)
                      · cutSum (weight 2 branch10), branch2, branch0, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqa), surplus
      · cutSum (weight 5 branch2), (weight 4 branch1), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
    · apply splitInteger c (4) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 4 branch1), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
        · cutSum (weight 4 branch3), (weight 11 branch0), (weight 2 hc1), (weight 2 hcut3), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hm9), (weight 2 hl4), (weight 4 hv9), (weight 2 surplus)

theorem case31010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger n0 (46) <;> intro branch2
      · cutSum (weight 2 branch2), (weight 8 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqa), (weight 4 hp1), large
      · apply splitInteger m4 (7) <;> intro branch3
        · cutSum (weight 2 branch3), (weight 3 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl4, (weight 2 hqa), (weight 4 hp1), large
        · apply splitInteger p (39) <;> intro branch4
          · apply splitInteger q1 (35) <;> intro branch5
            · cutSum (weight 2 branch5), hreserve1, (weight 2 zd), large
            · apply splitInteger p (38) <;> intro branch6
              · cutSum branch6, large
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (42) <;> intro branch8
                  · cutSum branch8, (weight 2 branch4), hphys, hp1
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))
                    · cutSum branch9, (weight 4 branch6), branch5, branch2, branch1, hc4, he, hr9, hreserve0, hcap, hv4, hqa
          · cutSum (weight 9 branch4), (weight 2 branch3), (weight 2 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 4 zd), (weight 2 hqa)
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 20 branch4), (weight 5 branch1), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch1), hgl, (weight 4 hI)
            · cutSum (weight 2 branch5), (weight 5 branch3), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (193) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger p (39) <;> intro branch6
              · apply splitInteger m4 (10) <;> intro branch7
                · apply splitInteger t0 (194) <;> intro branch8
                  · cutSum (weight 6 branch8), (weight 6 branch7), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                  · apply splitInteger n1 (30) <;> intro branch9
                    · apply splitInteger n0 (45) <;> intro branch10
                      · apply splitInteger d (0) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 2 branch7), (weight 4 branch6), (weight 2 branch3), branch0, hl4
                        · apply splitInteger m4 (8) <;> intro branch12
                          · cutSum (weight 8 branch12), (weight 8 branch10), (weight 17 branch4), (weight 5 branch0), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hr9), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 16 hI), (weight 8 hl4), (weight 8 hqa), outside
                          · apply splitInteger t0 (195) <;> intro branch13
                            · apply splitInteger m4 (9) <;> intro branch14
                              · cutSum (weight 6 branch14), (weight 6 branch13), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                              · apply splitInteger q1 (36) <;> intro branch15
                                · cutSum (weight 2 branch15), (weight 2 branch11), hreserve1, large
                                · cutSum (weight 2 branch15), (weight 2 branch14), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                            · apply splitInteger d (1) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch13), (weight 4 branch10), (weight 5 branch6), (weight 4 branch4), (weight 4 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                              · cutSum (weight 8 branch14), (weight 8 branch13), (weight 8 branch12), (weight 3 branch4), (weight 7 branch0), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hr9), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hqa), (weight 3 outside)
                      · apply splitInteger p (38) <;> intro branch11
                        · cutSum branch11, large
                        · apply splitInteger vertices (44) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                          · cutSum (weight 12 branch12), (weight 11 branch11), (weight 6 branch10), (weight 6 branch9), (weight 4 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hv4), (weight 6 hv9), (weight 6 hqa), (weight 4 outside)
                    · apply splitInteger m4 (9) <;> intro branch10
                      · apply splitInteger t0 (195) <;> intro branch11
                        · cutSum (weight 6 branch11), (weight 6 branch10), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                        · apply splitInteger d (0) <;> intro branch12
                          · apply splitInteger n1 (31) <;> intro branch13
                            · apply splitInteger n0 (46) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch12), (weight 2 branch10), (weight 4 branch6), branch4, branch3, hI, hl4
                              · apply splitInteger q1 (35) <;> intro branch15
                                · cutSum (weight 2 branch15), hreserve1, (weight 2 zd), large
                                · apply splitInteger p (38) <;> intro branch16
                                  · cutSum branch16, large
                                  · apply splitInteger vertices (44) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                                    · cutSum branch17, branch13, branch12, branch10, hv4
                            · apply splitInteger t0 (196) <;> intro branch14
                              · apply splitInteger m4 (8) <;> intro branch15
                                · cutSum (weight 6 branch15), (weight 6 branch14), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                                · cutSum (weight 6 branch15), (weight 6 branch13), (weight 6 branch11), (weight 2 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hr9), (weight 3 hreserve1), (weight 6 hcap), (weight 6 zd), (weight 6 hqa), (weight 2 outside), large
                              · cutSum (weight 12 branch14), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
                          · apply splitInteger m4 (8) <;> intro branch13
                            · apply splitInteger t0 (196) <;> intro branch14
                              · cutSum (weight 6 branch14), (weight 6 branch13), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                              · cutSum (weight 12 branch14), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
                            · cutSum (weight 6 branch13), (weight 6 branch12), (weight 6 branch11), (weight 6 branch9), (weight 2 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hr9), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hqa), (weight 2 outside), large
                      · apply splitInteger t0 (195) <;> intro branch11
                        · apply splitInteger q1 (35) <;> intro branch12
                          · cutSum (weight 2 branch12), hreserve1, (weight 2 zd), large
                          · cutSum (weight 2 branch12), (weight 2 branch10), (weight 2 branch9), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                        · cutSum (weight 8 branch11), (weight 8 branch10), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
                · apply splitInteger q1 (35) <;> intro branch8
                  · cutSum (weight 2 branch8), hreserve1, (weight 2 zd), large
                  · cutSum (weight 2 branch8), (weight 2 branch7), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
              · cutSum (weight 5 branch6), (weight 2 branch4), (weight 2 branch2), (weight 3 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · apply splitInteger p (40) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 5 branch0), hgl, (weight 4 hI), (weight 4 hphys)
              · cutSum (weight 10 branch6), (weight 5 branch4), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                    · apply splitInteger vertices (44) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · apply splitInteger vertices (41) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), (weight 8 branch1), hgl, (weight 4 hI), (weight 4 hphys)
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), hgl, (weight 4 hI)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger t0 (196) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 4 branch8), (weight 7 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                    · apply splitInteger m4 (10) <;> intro branch10
                      · apply splitInteger t0 (197) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 2 branch7), (weight 2 branch5), branch2, (weight 2 hreserve0), hl4
                        · cutSum (weight 4 branch11), (weight 3 branch7), branch6, (weight 4 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 3 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger vertices (45) <;> intro branch1
    · apply splitInteger vertices (43) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch1), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 10 branch3), (weight 4 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
          · apply splitInteger vertices (44) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
            · cutSum (weight 4 branch5), (weight 10 branch3), (weight 5 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
    · apply splitInteger p (37) <;> intro branch2
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (36) <;> intro branch4
          · apply splitInteger vertices (49) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 zc), (weight 4 hphys), surplus
            · cutSum (weight 12 branch5), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 13 zc), (weight 16 hf4), (weight 2 hm9), (weight 6 hvc9), (weight 16 hqa), (weight 8 hcd), (weight 9 surplus)
          · apply splitInteger c (0) <;> intro branch5
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 zc), surplus
              · cutSum (weight 18 branch6), (weight 19 branch5), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hf4), hm9, (weight 3 hl9), (weight 8 hqa), hcd
            · apply splitInteger vertices (48) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch2), (weight 4 hphys), surplus
              · cutSum (weight 8 branch6), (weight 10 branch4), (weight 3 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 4 hqa), (weight 2 hcd), surplus
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 5 branch3), (weight 10 branch2), (weight 4 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
        · apply splitInteger p (38) <;> intro branch4
          · apply splitInteger vertices (46) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 branch3), (weight 4 hphys), surplus
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch3), surplus
              · cutSum (weight 4 branch6), branch2, (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
          · cutSum (weight 10 branch4), (weight 4 branch1), (weight 5 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
  · apply splitInteger vertices (45) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 5 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 7 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqa), (weight 2 hcd), (weight 3 surplus)
        · cutSum (weight 10 branch3), (weight 5 branch2), (weight 4 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
      · cutSum (weight 7 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 2 hm9), (weight 6 hl9), (weight 16 hqa), (weight 2 hcd), (weight 9 surplus)

theorem case31100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger n0 (46) <;> intro branch2
      · cutSum (weight 2 branch2), (weight 8 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqa), (weight 4 hp1), large
      · apply splitInteger t0 (196) <;> intro branch3
        · apply splitInteger q1 (35) <;> intro branch4
          · cutSum (weight 2 branch4), hreserve1, (weight 2 zd), large
          · apply splitInteger p (38) <;> intro branch5
            · cutSum branch5, large
            · apply splitInteger p (39) <;> intro branch6
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (42) <;> intro branch8
                  · cutSum branch8, (weight 2 branch6), hphys, hp1
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))
                    · cutSum branch9, (weight 4 branch5), branch4, branch2, branch1, hc4, he, hr9, hreserve0, hcap, hv4, hqa
              · cutSum (weight 3 branch6), branch3, branch2, hreserve0, zd
        · cutSum (weight 5 branch3), branch2, (weight 6 branch1), (weight 6 hc4), (weight 6 he), (weight 6 hr9), hreserve0, (weight 3 hreserve1), (weight 6 hcap), zd, (weight 6 hf4), (weight 6 hqa), (weight 6 hp1)
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 20 branch4), (weight 5 branch1), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch1), hgl, (weight 4 hI)
            · cutSum (weight 2 branch5), (weight 5 branch3), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (193) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger m4 (10) <;> intro branch6
              · apply splitInteger t0 (194) <;> intro branch7
                · cutSum (weight 6 branch7), (weight 6 branch6), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                · apply splitInteger m4 (9) <;> intro branch8
                  · apply splitInteger t0 (195) <;> intro branch9
                    · cutSum (weight 6 branch9), (weight 6 branch8), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                    · apply splitInteger p (39) <;> intro branch10
                      · apply splitInteger t0 (196) <;> intro branch11
                        · apply splitInteger m4 (8) <;> intro branch12
                          · cutSum (weight 6 branch12), (weight 6 branch11), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                          · apply splitInteger d (1) <;> intro branch13
                            · apply splitInteger n1 (31) <;> intro branch14
                              · apply splitInteger p (38) <;> intro branch15
                                · cutSum branch15, large
                                · apply splitInteger vertices (44) <;> intro branch16
                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                                  · cutSum (weight 8 branch16), branch12, (weight 8 branch9), (weight 3 branch4), (weight 8 hc4), (weight 8 he), (weight 7 hr9), (weight 4 hreserve1), (weight 8 hcap), (weight 7 hv4), hv9, (weight 8 hqa), (weight 3 outside)
                              · cutSum (weight 6 branch14), (weight 6 branch12), (weight 6 branch9), (weight 2 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hr9), (weight 3 hreserve1), (weight 6 hcap), (weight 6 zd), (weight 6 hqa), (weight 2 outside), large
                            · cutSum (weight 8 branch13), (weight 8 branch12), (weight 8 branch9), (weight 3 branch4), (weight 7 branch0), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hr9), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hqa), (weight 3 outside)
                        · cutSum (weight 12 branch11), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
                      · cutSum (weight 5 branch10), (weight 2 branch4), (weight 2 branch2), (weight 3 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
                  · apply splitInteger n0 (45) <;> intro branch9
                    · apply splitInteger q1 (36) <;> intro branch10
                      · apply splitInteger p (39) <;> intro branch11
                        · apply splitInteger d (0) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 4 branch11), (weight 2 branch9), (weight 2 branch6), branch4, branch3, hI, hl4
                          · cutSum (weight 2 branch12), (weight 2 branch10), hreserve1, large
                        · cutSum (weight 5 branch11), (weight 2 branch4), (weight 2 branch2), (weight 3 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
                      · cutSum (weight 2 branch10), (weight 2 branch8), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                    · apply splitInteger n1 (30) <;> intro branch10
                      · apply splitInteger t0 (195) <;> intro branch11
                        · apply splitInteger q1 (35) <;> intro branch12
                          · cutSum (weight 2 branch12), hreserve1, (weight 2 zd), large
                          · apply splitInteger p (38) <;> intro branch13
                            · cutSum branch13, large
                            · apply splitInteger p (39) <;> intro branch14
                              · apply splitInteger vertices (44) <;> intro branch15
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                                · cutSum (weight 12 branch15), (weight 11 branch13), (weight 6 branch10), (weight 6 branch9), (weight 4 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hv4), (weight 6 hv9), (weight 6 hqa), (weight 4 outside)
                              · cutSum (weight 3 branch14), branch11, branch9, hreserve0, zd
                        · cutSum (weight 8 branch11), (weight 8 branch8), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
                      · apply splitInteger t0 (195) <;> intro branch11
                        · apply splitInteger q1 (35) <;> intro branch12
                          · cutSum (weight 2 branch12), hreserve1, (weight 2 zd), large
                          · cutSum (weight 2 branch12), (weight 2 branch10), (weight 2 branch8), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                        · cutSum (weight 8 branch11), (weight 8 branch8), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
              · apply splitInteger q1 (35) <;> intro branch7
                · cutSum (weight 2 branch7), hreserve1, (weight 2 zd), large
                · cutSum (weight 2 branch7), (weight 2 branch6), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · apply splitInteger p (40) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 5 branch0), hgl, (weight 4 hI), (weight 4 hphys)
              · cutSum (weight 10 branch6), (weight 5 branch4), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                    · apply splitInteger vertices (44) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · apply splitInteger vertices (41) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), (weight 8 branch1), hgl, (weight 4 hI), (weight 4 hphys)
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), hgl, (weight 4 hI)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger t0 (196) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 4 branch8), (weight 7 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                    · apply splitInteger m4 (10) <;> intro branch10
                      · apply splitInteger t0 (197) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 2 branch7), (weight 2 branch5), branch2, (weight 2 hreserve0), hl4
                        · cutSum (weight 4 branch11), (weight 3 branch7), branch6, (weight 4 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 3 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger vertices (45) <;> intro branch1
    · apply splitInteger vertices (43) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch1), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 10 branch3), (weight 4 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
          · apply splitInteger vertices (44) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
            · cutSum (weight 4 branch5), (weight 10 branch3), (weight 5 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
    · apply splitInteger p (37) <;> intro branch2
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (36) <;> intro branch4
          · apply splitInteger vertices (49) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 zc), (weight 4 hphys), surplus
            · cutSum (weight 12 branch5), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 13 zc), (weight 8 hf4), (weight 8 hf9), (weight 2 hm9), (weight 6 hvc9), (weight 16 hqa), (weight 8 hcb), (weight 9 surplus)
          · apply splitInteger c (0) <;> intro branch5
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 zc), surplus
              · cutSum (weight 18 branch6), (weight 19 branch5), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 7 hf4), hf9, hm9, (weight 3 hl9), (weight 8 hqa), hcb
            · apply splitInteger vertices (48) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch2), (weight 4 hphys), surplus
              · cutSum (weight 8 branch6), (weight 10 branch4), (weight 3 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hvc9), (weight 4 hqa), (weight 2 hcb), surplus
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 5 branch3), (weight 10 branch2), (weight 4 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
        · apply splitInteger p (38) <;> intro branch4
          · apply splitInteger vertices (46) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 branch3), (weight 4 hphys), surplus
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch3), surplus
              · cutSum (weight 4 branch6), branch2, (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
          · cutSum (weight 10 branch4), (weight 4 branch1), (weight 5 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
  · apply splitInteger vertices (45) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 5 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 7 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 4 hqa), (weight 2 hcb), (weight 3 surplus)
        · cutSum (weight 10 branch3), (weight 5 branch2), (weight 4 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
      · cutSum (weight 7 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 14 hf4), (weight 2 hf9), (weight 2 hm9), (weight 6 hl9), (weight 16 hqa), (weight 2 hcb), (weight 9 surplus)

theorem case31110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger n0 (46) <;> intro branch2
      · cutSum (weight 2 branch2), (weight 8 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqa), (weight 4 hp1), large
      · apply splitInteger t0 (196) <;> intro branch3
        · apply splitInteger q1 (35) <;> intro branch4
          · cutSum (weight 2 branch4), hreserve1, (weight 2 zd), large
          · apply splitInteger p (38) <;> intro branch5
            · cutSum branch5, large
            · apply splitInteger p (39) <;> intro branch6
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (42) <;> intro branch8
                  · cutSum branch8, (weight 2 branch6), hphys, hp1
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))
                    · cutSum branch9, (weight 4 branch5), branch4, branch2, branch1, hc4, he, hr9, hreserve0, hcap, hv4, hqa
              · cutSum (weight 3 branch6), branch3, branch2, hreserve0, zd
        · cutSum (weight 5 branch3), branch2, (weight 6 branch1), (weight 6 hc4), (weight 6 he), (weight 6 hr9), hreserve0, (weight 3 hreserve1), (weight 6 hcap), zd, (weight 6 hf4), (weight 6 hqa), (weight 6 hp1)
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 20 branch4), (weight 5 branch1), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch1), hgl, (weight 4 hI)
            · cutSum (weight 2 branch5), (weight 5 branch3), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (193) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger p (39) <;> intro branch6
              · apply splitInteger t0 (195) <;> intro branch7
                · apply splitInteger m4 (10) <;> intro branch8
                  · apply splitInteger m4 (9) <;> intro branch9
                    · cutSum (weight 6 branch9), (weight 6 branch7), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                    · apply splitInteger t0 (194) <;> intro branch10
                      · cutSum (weight 6 branch10), (weight 6 branch8), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                      · apply splitInteger n1 (30) <;> intro branch11
                        · apply splitInteger d (0) <;> intro branch12
                          · apply splitInteger q1 (35) <;> intro branch13
                            · cutSum (weight 2 branch13), hreserve1, (weight 2 zd), large
                            · apply splitInteger p (38) <;> intro branch14
                              · cutSum branch14, large
                              · apply splitInteger n0 (45) <;> intro branch15
                                · cutSum (weight 2 branch15), (weight 2 branch12), (weight 2 branch8), (weight 4 branch6), branch4, branch3, hI, hl4
                                · apply splitInteger vertices (44) <;> intro branch16
                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                                  · cutSum branch16, branch12, branch11, branch8, hv4
                          · apply splitInteger q1 (36) <;> intro branch13
                            · cutSum (weight 2 branch13), (weight 2 branch12), hreserve1, large
                            · cutSum (weight 2 branch13), (weight 2 branch9), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                        · apply splitInteger q1 (35) <;> intro branch12
                          · cutSum (weight 2 branch12), hreserve1, (weight 2 zd), large
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch9), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                  · apply splitInteger q1 (35) <;> intro branch9
                    · cutSum (weight 2 branch9), hreserve1, (weight 2 zd), large
                    · cutSum (weight 2 branch9), (weight 2 branch8), (weight 3 branch4), (weight 2 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqa), outside
                · apply splitInteger m4 (9) <;> intro branch8
                  · apply splitInteger t0 (196) <;> intro branch9
                    · apply splitInteger m4 (8) <;> intro branch10
                      · cutSum (weight 6 branch10), (weight 6 branch9), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                      · apply splitInteger d (1) <;> intro branch11
                        · apply splitInteger n1 (31) <;> intro branch12
                          · apply splitInteger p (38) <;> intro branch13
                            · cutSum branch13, large
                            · apply splitInteger vertices (44) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))))
                              · cutSum (weight 8 branch14), branch10, (weight 8 branch7), (weight 3 branch4), (weight 8 hc4), (weight 8 he), (weight 7 hr9), (weight 4 hreserve1), (weight 8 hcap), (weight 7 hv4), hv9, (weight 8 hqa), (weight 3 outside)
                          · cutSum (weight 6 branch12), (weight 6 branch10), (weight 6 branch7), (weight 2 branch4), (weight 6 hc4), (weight 6 he), (weight 6 hr9), (weight 3 hreserve1), (weight 6 hcap), (weight 6 zd), (weight 6 hqa), (weight 2 outside), large
                        · cutSum (weight 8 branch11), (weight 8 branch10), (weight 8 branch7), (weight 3 branch4), (weight 7 branch0), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hr9), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hqa), (weight 3 outside)
                    · cutSum (weight 12 branch9), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
                  · cutSum (weight 8 branch8), (weight 8 branch7), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
              · cutSum (weight 5 branch6), (weight 2 branch4), (weight 2 branch2), (weight 3 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · apply splitInteger p (40) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 5 branch0), hgl, (weight 4 hI), (weight 4 hphys)
              · cutSum (weight 10 branch6), (weight 5 branch4), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                    · apply splitInteger vertices (44) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · apply splitInteger vertices (41) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), (weight 8 branch1), hgl, (weight 4 hI), (weight 4 hphys)
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), hgl, (weight 4 hI)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger t0 (196) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 4 branch8), (weight 7 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                    · apply splitInteger m4 (10) <;> intro branch10
                      · apply splitInteger t0 (197) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 2 branch7), (weight 2 branch5), branch2, (weight 2 hreserve0), hl4
                        · cutSum (weight 4 branch11), (weight 3 branch7), branch6, (weight 4 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf4), hv4, (weight 4 hqa)
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 3 branch5), (weight 4 branch2), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger vertices (45) <;> intro branch0
  · apply splitInteger p (38) <;> intro branch1
    · cutSum (weight 8 branch1), (weight 4 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger c (1) <;> intro branch2
      · apply splitInteger vertices (43) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 10 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
          · apply splitInteger vertices (44) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
            · cutSum (weight 4 branch5), (weight 5 branch2), (weight 10 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
      · cutSum (weight 5 branch2), (weight 4 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
  · apply splitInteger p (37) <;> intro branch1
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger p (36) <;> intro branch3
        · apply splitInteger vertices (49) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 zc), (weight 4 hphys), surplus
          · cutSum (weight 12 branch4), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 13 zc), (weight 4 hf4), (weight 8 hm9), (weight 12 hv4), (weight 16 hqa), (weight 8 hcd), (weight 9 surplus)
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger c (0) <;> intro branch5
            · cutSum (weight 19 branch5), (weight 18 branch4), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 2 hf4), (weight 6 hf9), hm9, (weight 3 hl4), (weight 8 hqa), hcd
            · apply splitInteger vertices (48) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch1), (weight 4 hphys), surplus
              · cutSum (weight 14 branch6), (weight 13 branch3), (weight 10 hc4), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 10 hqa), (weight 5 hcd), (weight 4 surplus)
    · apply splitInteger c (0) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch1), (weight 4 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
      · apply splitInteger p (38) <;> intro branch3
        · apply splitInteger vertices (46) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 branch2), (weight 4 hphys), surplus
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch2), surplus
              · cutSum (weight 4 branch6), (weight 5 branch5), branch1, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
            · cutSum (weight 7 branch5), (weight 6 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqa), (weight 2 hcd), (weight 3 surplus)
        · apply splitInteger c (2) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 10 branch3), (weight 4 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
          · cutSum (weight 7 branch4), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 2 hm9), (weight 6 hl9), (weight 16 hqa), (weight 2 hcd), (weight 9 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end
