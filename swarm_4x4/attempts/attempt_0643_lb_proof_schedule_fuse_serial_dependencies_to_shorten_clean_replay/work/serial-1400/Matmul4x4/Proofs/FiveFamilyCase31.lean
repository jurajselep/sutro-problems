import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case31000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger p (39) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), (weight 4 hp1), large
      · apply splitInteger vertices (43) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 8 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), hgl, (weight 4 hI)
          · apply splitInteger g (0) <;> intro branch5
            · cutSum (weight 4 branch5), branch2, hgl
            · apply splitInteger t0 (194) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 18 branch5), (weight 5 branch4), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
              · apply splitInteger m4 (9) <;> intro branch7
                · apply splitInteger t0 (195) <;> intro branch8
                  · cutSum (weight 6 branch8), (weight 6 branch7), branch5, (weight 6 branch4), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                  · cutSum (weight 12 branch8), (weight 4 branch5), branch4, (weight 11 branch3), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
                · cutSum (weight 8 branch7), (weight 8 branch6), (weight 3 branch5), (weight 8 branch3), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
    · cutSum (weight 10 branch1), (weight 5 branch0), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · cutSum (weight 20 branch5), (weight 5 branch0), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · cutSum (weight 2 branch9), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · cutSum (weight 10 branch5), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger c (0) <;> intro branch0
  · apply splitInteger p (36) <;> intro branch1
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 10 branch2), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 4 hqa), (weight 4 hcc), (weight 3 surplus)
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
        · cutSum (weight 4 branch3), (weight 10 branch2), (weight 5 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
      · cutSum (weight 4 branch2), (weight 10 branch1), (weight 5 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
  · apply splitInteger vertices (48) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 5 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
    · apply splitInteger c (1) <;> intro branch2
      · apply splitInteger p (36) <;> intro branch3
        · apply splitInteger vertices (50) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 branch0), (weight 4 hphys), surplus
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch0), surplus
            · cutSum (weight 4 branch5), (weight 2 branch4), branch3, (weight 4 branch2), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hqa), (weight 2 hcc)
        · cutSum (weight 10 branch3), (weight 5 branch2), (weight 4 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl4), (weight 4 hv9), (weight 4 hqa), surplus
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger p (36) <;> intro branch5
            · cutSum (weight 10 branch5), (weight 7 branch2), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf9), (weight 4 hqa), (weight 4 hca), (weight 3 surplus)
            · cutSum (weight 10 branch5), (weight 5 branch4), (weight 4 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), surplus
          · cutSum (weight 7 branch4), (weight 24 hc4), (weight 24 he), (weight 20 hreserve0), (weight 12 hreserve1), (weight 24 hcap), (weight 24 hf4), (weight 10 hl9), (weight 24 hqa), (weight 4 hcc), (weight 13 surplus)

theorem case31010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), (weight 4 hp1), large
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · cutSum (weight 10 branch3), (weight 5 branch0), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (194) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger m4 (9) <;> intro branch6
              · apply splitInteger t0 (195) <;> intro branch7
                · cutSum (weight 6 branch7), (weight 6 branch6), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                · cutSum (weight 12 branch7), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
              · cutSum (weight 8 branch6), (weight 8 branch5), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · cutSum (weight 20 branch5), (weight 5 branch0), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · cutSum (weight 2 branch9), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · cutSum (weight 10 branch5), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger vertices (47) <;> intro branch0
  · cutSum (weight 4 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
  · apply splitInteger p (36) <;> intro branch1
    · cutSum (weight 6 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 4 hqa), (weight 2 hcd), (weight 3 surplus)
    · cutSum (weight 13 branch1), (weight 14 branch0), (weight 10 hc4), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 10 hqa), (weight 5 hcd), (weight 4 surplus)

theorem case31100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), (weight 4 hp1), large
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · cutSum (weight 10 branch3), (weight 5 branch0), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (194) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger m4 (9) <;> intro branch6
              · apply splitInteger t0 (195) <;> intro branch7
                · cutSum (weight 6 branch7), (weight 6 branch6), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                · cutSum (weight 12 branch7), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
              · cutSum (weight 8 branch6), (weight 8 branch5), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · cutSum (weight 20 branch5), (weight 5 branch0), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · cutSum (weight 2 branch9), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · cutSum (weight 10 branch5), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger vertices (47) <;> intro branch0
  · cutSum (weight 4 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
  · apply splitInteger p (36) <;> intro branch1
    · cutSum (weight 6 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 4 hqa), (weight 2 hcb), (weight 3 surplus)
    · cutSum (weight 13 branch1), (weight 14 branch0), (weight 10 hc4), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), hf4, (weight 5 hf9), (weight 4 hv4), (weight 5 hvc9), (weight 10 hqa), (weight 5 hcb), (weight 4 surplus)

theorem case31110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger c (1) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), (weight 4 hp1), large
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 branch1), hgl, (weight 4 hI), (weight 4 hphys)
        · cutSum (weight 10 branch3), (weight 5 branch0), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch1), hgl, (weight 4 hI)
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch1, hgl
          · apply splitInteger t0 (194) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 18 branch4), (weight 5 branch3), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqa), (weight 7 outside)
            · apply splitInteger m4 (9) <;> intro branch6
              · apply splitInteger t0 (195) <;> intro branch7
                · cutSum (weight 6 branch7), (weight 6 branch6), branch4, (weight 6 branch3), (weight 6 hreserve0), (weight 3 hl4), outside, (weight 2 large)
                · cutSum (weight 12 branch7), (weight 4 branch4), branch3, (weight 11 branch2), (weight 12 hc4), (weight 12 he), (weight 12 hr9), (weight 6 hreserve1), (weight 12 hcap), hf4, (weight 11 hv4), (weight 12 hqa), (weight 4 outside)
              · cutSum (weight 8 branch6), (weight 8 branch5), (weight 3 branch4), (weight 8 branch2), (weight 7 branch0), (weight 8 hc4), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hv9), (weight 8 hqa), (weight 3 outside)
  · apply splitInteger p (41) <;> intro branch1
    · apply splitInteger c (3) <;> intro branch2
      · apply splitInteger p (39) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch0), hgl, (weight 4 outside)
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger vertices (42) <;> intro branch5
            · cutSum (weight 20 branch5), (weight 5 branch0), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch0), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch0, hgl
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · cutSum (weight 2 branch9), (weight 2 branch7), (weight 3 branch4), (weight 5 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                  · cutSum (weight 5 branch8), (weight 2 branch7), (weight 2 branch5), (weight 3 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
          · apply splitInteger p (40) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 13 branch4), hgl, (weight 4 outside)
            · cutSum (weight 10 branch5), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 139 branch1), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case31111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger vertices (47) <;> intro branch0
  · cutSum (weight 4 branch0), (weight 16 hc4), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 5 zc), (weight 16 hf9), (weight 8 hl4), (weight 4 hphys), (weight 16 hqa), (weight 9 surplus)
  · apply splitInteger p (36) <;> intro branch1
    · cutSum (weight 6 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 4 hqa), (weight 2 hcd), (weight 3 surplus)
    · cutSum (weight 13 branch1), (weight 14 branch0), (weight 10 hc4), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 6 hf4), (weight 4 hv4), (weight 5 hvc9), (weight 10 hqa), (weight 5 hcd), (weight 4 surplus)

end Matmul4x4.Proofs.FiveFamilyCounts
