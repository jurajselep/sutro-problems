import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.Cap448FamilyTypes

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case30000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, hhall, (weight 2 hcap), (weight 2 zd), (weight 2 hqa), (weight 5 hp0)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 20 branch4), (weight 5 branch3), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch3), hgl, (weight 4 hI)
              · cutSum (weight 2 branch6), (weight 5 branch5), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa), (weight 5 hp0)
            · apply splitInteger p (40) <;> intro branch6
              · apply splitInteger vertices (42) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 8 branch6), (weight 5 branch5), hgl, (weight 4 hI), (weight 4 hphys)
                · apply splitInteger dd (122) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 5 branch5), hgl, (weight 4 hI)
                  · apply splitInteger g (0) <;> intro branch9
                    · cutSum (weight 4 branch9), branch5, hgl
                    · apply splitInteger p (39) <;> intro branch10
                      · cutSum branch10, hp0
                      · apply splitInteger vertices (43) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                        · apply splitInteger vertices (44) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                          · cutSum (weight 2 branch12), (weight 5 branch10), (weight 2 branch9), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
              · cutSum (weight 10 branch6), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
      · apply splitInteger p (40) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch2), hgl, (weight 4 outside)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), hgl, (weight 4 hI)
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch2, hgl
              · apply splitInteger t0 (196) <;> intro branch7
                · cutSum (weight 2 branch7), (weight 4 branch6), (weight 7 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                · apply splitInteger m4 (10) <;> intro branch8
                  · apply splitInteger t0 (197) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch8), branch6, branch5, (weight 2 branch3), (weight 2 hreserve0), hI, hl4
                    · cutSum (weight 4 branch9), (weight 3 branch6), branch4, branch1, (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hI), (weight 3 hf4), hv4, (weight 4 hqa)
                  · cutSum (weight 2 branch8), (weight 2 branch7), (weight 3 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 139 branch0), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case30001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

theorem case30010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger vertices (42) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, hhall, (weight 2 hcap), (weight 2 zd), (weight 2 hqa), (weight 5 hp0)
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger vertices (41) <;> intro branch6
              · cutSum (weight 20 branch6), (weight 5 branch4), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
              · apply splitInteger dd (121) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), hgl, (weight 4 hI)
                · cutSum (weight 2 branch7), (weight 5 branch5), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa), (weight 5 hp0)
            · apply splitInteger p (40) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 5 branch5), (weight 4 branch3), hgl, (weight 4 hI), (weight 4 hphys)
              · cutSum (weight 10 branch6), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, hhall9, (weight 2 hcap), (weight 2 hv4), (weight 2 hqa), (weight 5 hp0)
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), hgl, (weight 4 hI)
            · apply splitInteger c (1) <;> intro branch6
              · cutSum (weight 5 branch6), (weight 2 branch5), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa), (weight 5 hp0)
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch6), hgl, (weight 4 hI)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch6, hgl
                  · apply splitInteger p (39) <;> intro branch9
                    · cutSum branch9, hp0
                    · apply splitInteger p (40) <;> intro branch10
                      · apply splitInteger vertices (43) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                        · apply splitInteger vertices (44) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                          · cutSum (weight 2 branch12), (weight 5 branch9), (weight 2 branch8), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                      · cutSum (weight 5 branch10), (weight 2 branch8), (weight 2 branch3), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
      · apply splitInteger p (40) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch2), hgl, (weight 4 outside)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), hgl, (weight 4 hI)
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch2, hgl
              · apply splitInteger t0 (196) <;> intro branch7
                · cutSum (weight 2 branch7), (weight 4 branch6), (weight 7 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                · apply splitInteger m4 (10) <;> intro branch8
                  · apply splitInteger t0 (197) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch8), branch6, branch5, (weight 2 branch3), (weight 2 hreserve0), hI, hl4
                    · cutSum (weight 4 branch9), (weight 3 branch6), branch4, branch1, (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hI), (weight 3 hf4), hv4, (weight 4 hqa)
                  · cutSum (weight 2 branch8), (weight 2 branch7), (weight 3 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 139 branch0), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case30011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

theorem case30100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger vertices (42) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, hhall, (weight 2 hcap), (weight 2 zd), (weight 2 hqa), (weight 5 hp0)
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger vertices (41) <;> intro branch6
              · cutSum (weight 20 branch6), (weight 5 branch4), (weight 16 hc1), (weight 16 hc4), (weight 16 he), (weight 16 hr9), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 9 hgl), (weight 16 zd), (weight 36 hI), (weight 8 hl4), (weight 20 hphys), (weight 16 hqa)
              · apply splitInteger dd (121) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), hgl, (weight 4 hI)
                · cutSum (weight 2 branch7), (weight 5 branch5), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa), (weight 5 hp0)
            · apply splitInteger p (40) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 5 branch5), (weight 4 branch3), hgl, (weight 4 hI), (weight 4 hphys)
              · cutSum (weight 10 branch6), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, hhall9, (weight 2 hcap), (weight 2 hv4), (weight 2 hqa), (weight 5 hp0)
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), hgl, (weight 4 hI)
            · apply splitInteger c (1) <;> intro branch6
              · cutSum (weight 5 branch6), (weight 2 branch5), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa), (weight 5 hp0)
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch6), hgl, (weight 4 hI)
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch6, hgl
                  · apply splitInteger p (39) <;> intro branch9
                    · cutSum branch9, hp0
                    · apply splitInteger p (40) <;> intro branch10
                      · apply splitInteger vertices (43) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                        · apply splitInteger vertices (44) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                          · cutSum (weight 2 branch12), (weight 5 branch9), (weight 2 branch8), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
                      · cutSum (weight 5 branch10), (weight 2 branch8), (weight 2 branch3), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
      · apply splitInteger p (40) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch2), hgl, (weight 4 outside)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), hgl, (weight 4 hI)
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch2, hgl
              · apply splitInteger t0 (196) <;> intro branch7
                · cutSum (weight 2 branch7), (weight 4 branch6), (weight 7 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                · apply splitInteger m4 (10) <;> intro branch8
                  · apply splitInteger t0 (197) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch8), branch6, branch5, (weight 2 branch3), (weight 2 hreserve0), hI, hl4
                    · cutSum (weight 4 branch9), (weight 3 branch6), branch4, branch1, (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hI), (weight 3 hf4), hv4, (weight 4 hqa)
                  · cutSum (weight 2 branch8), (weight 2 branch7), (weight 3 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 139 branch0), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case30101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

theorem case30110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger vertices (42) <;> intro branch3
        · apply splitInteger p (40) <;> intro branch4
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger vertices (41) <;> intro branch6
              · apply splitInteger c (0) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, hhall, (weight 2 hcap), (weight 2 zd), (weight 2 hqa), (weight 5 hp0)
                · cutSum (weight 5 branch7), (weight 4 branch6), (weight 8 branch4), hgl, (weight 4 hI), (weight 4 hphys)
              · apply splitInteger dd (121) <;> intro branch7
                · apply splitInteger c (0) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, hhall, (weight 2 hcap), (weight 2 zd), (weight 2 hqa), (weight 5 hp0)
                  · cutSum (weight 5 branch8), (weight 4 branch7), hgl, (weight 4 hI)
                · cutSum (weight 2 branch7), (weight 5 branch5), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, (weight 2 hqa), (weight 5 hp0)
            · cutSum (weight 5 branch5), (weight 8 branch4), (weight 4 branch3), hgl, (weight 4 hI), (weight 4 hphys)
          · cutSum (weight 10 branch4), (weight 5 branch2), (weight 4 hc1), (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl4), (weight 4 hqa)
        · apply splitInteger dd (122) <;> intro branch4
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger dd (121) <;> intro branch6
              · apply splitInteger c (0) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, hhall, (weight 2 hcap), (weight 2 hv9), (weight 2 hqa), (weight 5 hp0)
                · cutSum (weight 5 branch7), (weight 4 branch6), hgl, (weight 4 hI)
              · cutSum (weight 2 branch6), (weight 5 branch5), (weight 2 branch3), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa), (weight 5 hp0)
            · cutSum (weight 5 branch5), (weight 4 branch4), hgl, (weight 4 hI)
          · apply splitInteger g (0) <;> intro branch5
            · cutSum (weight 20 branch5), (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 5 hgl), (weight 2 hf9), hl4, (weight 2 hqa), hp0
            · apply splitInteger p (40) <;> intro branch6
              · apply splitInteger p (39) <;> intro branch7
                · cutSum branch7, hp0
                · apply splitInteger c (1) <;> intro branch8
                  · cutSum (weight 5 branch8), branch7, (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                    · apply splitInteger vertices (44) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))))))
                      · cutSum (weight 2 branch10), (weight 5 branch7), (weight 2 branch5), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hv4), (weight 2 hqa)
              · cutSum (weight 5 branch6), (weight 2 branch5), (weight 2 branch3), (weight 3 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hI), hl4, (weight 2 hv9), (weight 2 hqa)
      · apply splitInteger p (40) <;> intro branch3
        · cutSum (weight 16 branch3), (weight 13 branch2), hgl, (weight 4 outside)
        · apply splitInteger vertices (41) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), hgl, (weight 4 hI)
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch2, hgl
              · apply splitInteger t0 (196) <;> intro branch7
                · cutSum (weight 2 branch7), (weight 4 branch6), (weight 7 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 4 hI), hl4, hl9, (weight 2 hqa)
                · apply splitInteger m4 (10) <;> intro branch8
                  · apply splitInteger t0 (197) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch8), branch6, branch5, (weight 2 branch3), (weight 2 hreserve0), hI, hl4
                    · cutSum (weight 4 branch9), (weight 3 branch6), branch4, branch1, (weight 4 hc4), (weight 4 he), (weight 4 hr9), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hI), (weight 3 hf4), hv4, (weight 4 hqa)
                  · cutSum (weight 2 branch8), (weight 2 branch7), (weight 3 branch3), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hr9), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hqa)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 139 branch0), (weight 78 hc1), (weight 26 hcut3), (weight 78 he), (weight 52 hr9), (weight 78 hreserve0), (weight 39 hreserve1), (weight 78 hcap), (weight 23 hgl), (weight 78 zd), (weight 78 hI), (weight 26 hl4), (weight 13 hl9), (weight 14 outside)

theorem case30111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

end Matmul4x4.Proofs.Cap448FamilyCounts
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case21000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 2 hp1), (weight 5 large)
      · apply splitInteger vertices (43) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch2), hgl, (weight 4 hI)
          · apply splitInteger g (0) <;> intro branch5
            · cutSum (weight 4 branch5), branch2, hgl
            · apply splitInteger t0 (192) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 18 branch5), (weight 5 branch4), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqb), (weight 7 outside)
              · apply splitInteger q1 (35) <;> intro branch7
                · cutSum (weight 2 branch7), hreserve1, (weight 2 zd), large
                · cutSum (weight 2 branch7), (weight 3 branch5), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqb), (weight 2 hqfinal), outside
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · apply splitInteger p (40) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 25 branch1), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (hgu : 0 ≤ c-4*g+3) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88) (hcopyR9 : 0 ≤ 3*c+n0+t0+2*p+2*r9-2*dd-140) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger p (36) <;> intro branch1
    · apply splitInteger vertices (49) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger p (35) <;> intro branch3
        · apply splitInteger vertices (51) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (0) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 4 branch5), (weight 2 branch4), branch3, (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hqb), (weight 2 hcc)
              · apply splitInteger vertices (52) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch6), (weight 8 branch3), (weight 4 hphys), surplus
                · cutSum (weight 2 branch7), branch6, branch3, (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hqb), (weight 2 hcc), surplus
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger c (0) <;> intro branch5
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 zc), surplus
              · apply splitInteger c (-1) <;> intro branch7
                · cutSum branch7, zc
                · apply splitInteger vertices (50) <;> intro branch8
                  · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                  · apply splitInteger vertices (51) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))
                    · cutSum (weight 10 branch9), (weight 4 branch6), (weight 14 branch5), (weight 17 branch3), (weight 6 hc4), (weight 6 he), (weight 4 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hcopyR4), (weight 2 hv4), (weight 4 hv9), (weight 2 hvc9), (weight 6 hqb)
            · apply splitInteger vertices (50) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch1), (weight 4 hphys), surplus
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch5), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch5, hgl
                  · apply splitInteger t0 (191) <;> intro branch9
                    · apply splitInteger n1 (32) <;> intro branch10
                      · apply splitInteger m4 (12) <;> intro branch11
                        · apply splitInteger vertices (51) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                          · apply splitInteger vertices (52) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))
                            · cutSum (weight 10 branch13), (weight 4 branch7), (weight 14 branch4), (weight 17 branch3), (weight 6 hc4), (weight 6 he), (weight 4 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hcopyR4), (weight 2 hv4), (weight 4 hv9), (weight 2 hvc9), (weight 6 hqb)
                        · apply splitInteger m4 (14) <;> intro branch12
                          · apply splitInteger vertices (51) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                            · apply splitInteger vertices (52) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))
                              · cutSum (weight 10 branch14), (weight 4 branch7), (weight 14 branch4), (weight 17 branch3), (weight 6 hc4), (weight 6 he), (weight 4 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hcopyR4), (weight 2 hv4), (weight 4 hv9), (weight 2 hvc9), (weight 6 hqb)
                          · apply splitInteger vertices (51) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                            · cutSum (weight 4 branch13), (weight 2 branch12), (weight 6 branch4), (weight 9 branch3), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqb)
                      · apply splitInteger vertices (51) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                        · cutSum (weight 4 branch11), (weight 2 branch10), (weight 2 branch4), (weight 9 branch3), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqb), (weight 2 hqfinal)
                    · apply splitInteger n0 (45) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch7), (weight 5 branch4), branch1, (weight 2 hc1), (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb), (weight 2 hqfinal)
                      · apply splitInteger n1 (31) <;> intro branch11
                        · apply splitInteger n0 (46) <;> intro branch12
                          · apply splitInteger n1 (30) <;> intro branch13
                            · apply splitInteger vertices (51) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                              · cutSum (weight 2 branch14), (weight 2 branch9), (weight 2 branch4), (weight 3 branch3), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
                            · cutSum (weight 2 branch13), (weight 2 branch12), (weight 2 branch9), (weight 2 branch7), (weight 3 branch4), branch1, (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb), (weight 2 hqfinal)
                          · apply splitInteger vertices (51) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                            · cutSum (weight 2 branch13), (weight 2 branch9), (weight 2 branch4), (weight 3 branch3), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
                        · apply splitInteger vertices (51) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                          · cutSum (weight 2 branch12), (weight 2 branch9), (weight 2 branch4), (weight 3 branch3), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
          · apply splitInteger vertices (51) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch1), (weight 4 hphys), surplus
            · apply splitInteger c (2) <;> intro branch6
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger vertices (52) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))
                    · cutSum (weight 2 branch9), (weight 4 branch7), (weight 4 branch6), branch1, (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hqb), (weight 2 hcc)
              · cutSum (weight 7 branch6), (weight 10 branch1), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqb), (weight 4 hcc), (weight 3 surplus)
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger c (0) <;> intro branch5
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (48) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                · cutSum (weight 2 branch7), (weight 5 branch5), (weight 2 branch4), (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
            · apply splitInteger vertices (48) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch0), (weight 4 hphys), surplus
              · apply splitInteger vertices (49) <;> intro branch7
                · apply splitInteger c (1) <;> intro branch8
                  · apply splitInteger dd (122) <;> intro branch9
                    · cutSum (weight 4 branch9), (weight 5 branch5), surplus
                    · apply splitInteger g (0) <;> intro branch10
                      · cutSum (weight 4 branch10), branch5, hgl
                      · apply splitInteger t0 (191) <;> intro branch11
                        · apply splitInteger m4 (12) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch9), branch8, (weight 2 branch1), (weight 2 hreserve0), hl4
                          · apply splitInteger m4 (14) <;> intro branch13
                            · apply splitInteger m4 (13) <;> intro branch14
                              · apply splitInteger q1 (35) <;> intro branch15
                                · cutSum (weight 8 branch15), (weight 8 branch14), (weight 8 branch11), (weight 14 branch9), (weight 2 branch6), (weight 8 hreserve0), (weight 4 hreserve1), (weight 7 hm4), hvc4
                                · apply splitInteger n1 (30) <;> intro branch16
                                  · apply splitInteger t0 (190) <;> intro branch17
                                    · cutSum (weight 2 branch17), (weight 2 branch14), (weight 2 branch9), branch8, (weight 2 branch1), (weight 2 hreserve0), hl4
                                    · apply splitInteger q1 (37) <;> intro branch18
                                      · apply splitInteger n0 (45) <;> intro branch19
                                        · apply splitInteger d (2) <;> intro branch20
                                          · cutSum (weight 2 branch20), (weight 2 branch19), (weight 2 branch14), (weight 2 branch9), branch8, (weight 4 branch0), hl4
                                          · cutSum (weight 2 branch20), (weight 2 branch18), branch1, hreserve1
                                        · apply splitInteger q1 (36) <;> intro branch20
                                          · cutSum (weight 4 branch20), (weight 4 branch16), (weight 4 branch14), branch9, (weight 3 branch6), (weight 2 hreserve1), hf4, (weight 3 hv4)
                                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                                      · cutSum (weight 2 branch18), (weight 2 branch12), (weight 2 branch9), (weight 7 branch8), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), hl9, (weight 2 hqb)
                                  · apply splitInteger t0 (190) <;> intro branch17
                                    · cutSum (weight 2 branch17), (weight 2 branch14), (weight 2 branch9), branch8, (weight 2 branch1), (weight 2 hreserve0), hl4
                                    · apply splitInteger n0 (46) <;> intro branch18
                                      · apply splitInteger d (1) <;> intro branch19
                                        · cutSum (weight 2 branch19), branch18, branch14, (weight 2 branch6), hvc4
                                        · apply splitInteger q1 (36) <;> intro branch20
                                          · cutSum (weight 2 branch20), (weight 2 branch19), branch1, hreserve1
                                          · cutSum (weight 2 branch20), (weight 2 branch16), (weight 2 branch12), (weight 2 branch9), (weight 5 branch8), (weight 4 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), hl9, (weight 2 hqb)
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                              · apply splitInteger t0 (190) <;> intro branch15
                                · apply splitInteger q1 (35) <;> intro branch16
                                  · cutSum (weight 8 branch16), (weight 8 branch15), (weight 8 branch13), (weight 14 branch9), (weight 2 branch6), (weight 8 hreserve0), (weight 4 hreserve1), (weight 7 hm4), hvc4
                                  · apply splitInteger t0 (189) <;> intro branch17
                                    · cutSum (weight 2 branch17), (weight 2 branch13), (weight 2 branch9), branch8, (weight 2 branch1), (weight 2 hreserve0), hl4
                                    · apply splitInteger n0 (45) <;> intro branch18
                                      · apply splitInteger d (1) <;> intro branch19
                                        · cutSum (weight 2 branch19), branch18, branch13, (weight 2 branch6), hvc4
                                        · apply splitInteger q1 (36) <;> intro branch20
                                          · cutSum (weight 2 branch20), (weight 2 branch19), branch1, hreserve1
                                          · cutSum (weight 2 branch20), (weight 2 branch14), (weight 2 branch9), (weight 7 branch8), (weight 4 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), hl9, (weight 2 hqb)
                                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                                · cutSum (weight 4 branch15), (weight 4 branch14), (weight 3 branch9), (weight 8 branch8), branch6, (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb)
                            · cutSum (weight 2 branch13), (weight 4 branch9), (weight 6 branch8), branch1, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb)
                        · apply splitInteger m4 (12) <;> intro branch12
                          · apply splitInteger m4 (11) <;> intro branch13
                            · apply splitInteger t0 (192) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch13), (weight 2 branch9), branch8, (weight 2 branch1), (weight 2 hreserve0), hl4
                              · cutSum (weight 4 branch14), (weight 3 branch9), (weight 4 branch8), branch6, (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb), (weight 4 hqfinal)
                            · apply splitInteger n1 (32) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))
                              · cutSum (weight 2 branch14), (weight 4 branch9), (weight 2 branch8), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb), (weight 2 hqfinal)
                          · cutSum (weight 4 branch12), (weight 4 branch11), (weight 3 branch9), (weight 8 branch8), branch6, (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb)
                  · cutSum (weight 5 branch8), (weight 4 branch7), (weight 8 branch0), (weight 4 hphys), surplus
                · apply splitInteger dd (123) <;> intro branch8
                  · apply splitInteger c (1) <;> intro branch9
                    · apply splitInteger dd (122) <;> intro branch10
                      · cutSum (weight 4 branch10), (weight 5 branch5), surplus
                      · apply splitInteger g (0) <;> intro branch11
                        · cutSum (weight 4 branch11), branch5, hgl
                        · apply splitInteger n1 (30) <;> intro branch12
                          · apply splitInteger t0 (191) <;> intro branch13
                            · apply splitInteger m4 (12) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch13), (weight 2 branch10), branch9, (weight 2 branch1), (weight 2 hreserve0), hl4
                              · cutSum (weight 2 branch14), (weight 6 branch9), (weight 4 branch7), (weight 9 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqb)
                            · cutSum (weight 2 branch13), (weight 2 branch9), (weight 2 branch7), (weight 3 branch1), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
                          · cutSum (weight 2 branch12), (weight 2 branch9), (weight 4 branch7), (weight 9 branch1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqb), (weight 2 hqfinal)
                    · cutSum (weight 5 branch9), (weight 4 branch8), surplus
                  · apply splitInteger g (1) <;> intro branch9
                    · apply splitInteger m4 (13) <;> intro branch10
                      · apply splitInteger n4 (27) <;> intro branch11
                        · apply splitInteger n1 (29) <;> intro branch12
                          · apply splitInteger g (0) <;> intro branch13
                            · cutSum (weight 4 branch13), branch12, hc1, hgl
                            · apply splitInteger m4 (12) <;> intro branch14
                              · apply splitInteger q1 (39) <;> intro branch15
                                · cutSum (weight 4 branch15), (weight 4 branch14), (weight 4 branch12), branch8, (weight 3 branch7), (weight 2 hreserve1), hf4, (weight 3 hv4)
                                · apply splitInteger c (1) <;> intro branch16
                                  · cutSum branch16, branch12, hc1
                                  · apply splitInteger vertices (50) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                    · cutSum (weight 3 branch17), (weight 3 branch14), branch12, (weight 2 branch8), (weight 3 branch3), (weight 4 branch1), (weight 2 he), hreserve0, hreserve1, (weight 2 hcap), hcopyR9, (weight 3 hv4), (weight 2 hqb), (weight 2 hqfinal)
                              · apply splitInteger n4 (26) <;> intro branch15
                                · cutSum (weight 3 branch15), branch10, hqov
                                · apply splitInteger n0 (43) <;> intro branch16
                                  · cutSum (weight 14 branch16), (weight 12 branch15), (weight 2 branch10), (weight 26 branch8), (weight 37 branch3), (weight 12 hc1), (weight 12 he), (weight 10 hreserve0), (weight 6 hreserve1), (weight 12 hcap), (weight 5 hl4), (weight 6 hl9), (weight 2 hcopyR4), (weight 12 hqb)
                                  · apply splitInteger q1 (38) <;> intro branch17
                                    · cutSum (weight 4 branch17), (weight 4 branch12), (weight 4 branch10), branch8, (weight 3 branch7), (weight 2 hreserve1), hf4, (weight 3 hv4)
                                    · apply splitInteger c (1) <;> intro branch18
                                      · cutSum branch18, branch12, hc1
                                      · apply splitInteger vertices (50) <;> intro branch19
                                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                        · cutSum (weight 4 branch19), (weight 2 branch16), (weight 2 branch15), (weight 2 branch12), (weight 2 branch3), (weight 9 branch1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                          · apply splitInteger m4 (12) <;> intro branch13
                            · apply splitInteger c (1) <;> intro branch14
                              · cutSum (weight 5 branch14), (weight 4 branch8), branch1, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                              · apply splitInteger g (0) <;> intro branch15
                                · cutSum (weight 4 branch15), branch14, hgl
                                · apply splitInteger n1 (31) <;> intro branch16
                                  · apply splitInteger vertices (50) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                    · cutSum (weight 2 branch17), (weight 2 branch13), (weight 2 branch8), (weight 3 branch3), (weight 5 branch1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb), (weight 2 hqfinal)
                                  · cutSum (weight 2 branch16), (weight 4 branch8), (weight 2 branch3), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb), (weight 2 hqfinal)
                            · apply splitInteger n4 (26) <;> intro branch14
                              · cutSum (weight 3 branch14), branch10, hqov
                              · apply splitInteger c (1) <;> intro branch15
                                · cutSum (weight 3 branch15), (weight 2 branch14), (weight 4 branch8), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                                · apply splitInteger g (0) <;> intro branch16
                                  · cutSum (weight 4 branch16), branch15, hgl
                                  · apply splitInteger n1 (30) <;> intro branch17
                                    · apply splitInteger n0 (44) <;> intro branch18
                                      · cutSum (weight 2 branch18), (weight 2 branch14), (weight 2 branch12), (weight 4 branch8), (weight 4 branch3), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, hl9, (weight 2 hqb)
                                      · apply splitInteger q1 (37) <;> intro branch19
                                        · cutSum (weight 4 branch19), (weight 4 branch17), (weight 4 branch10), branch8, (weight 3 branch7), (weight 2 hreserve1), hf4, (weight 3 hv4)
                                        · apply splitInteger vertices (50) <;> intro branch20
                                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                          · cutSum (weight 4 branch20), branch18, (weight 2 branch14), branch13, (weight 2 branch3), (weight 9 branch1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, (weight 2 hqb)
                                    · cutSum (weight 2 branch17), (weight 2 branch14), (weight 2 branch13), (weight 4 branch8), (weight 2 branch3), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb)
                        · cutSum (weight 2 branch11), (weight 4 branch8), (weight 3 branch3), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                      · apply splitInteger m4 (15) <;> intro branch11
                        · apply splitInteger n1 (30) <;> intro branch12
                          · apply splitInteger t0 (191) <;> intro branch13
                            · apply splitInteger c (1) <;> intro branch14
                              · cutSum (weight 6 branch14), (weight 2 branch10), (weight 4 branch8), branch1, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb)
                              · apply splitInteger g (0) <;> intro branch15
                                · cutSum (weight 4 branch15), branch14, hgl
                                · apply splitInteger vertices (50) <;> intro branch16
                                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))
                                  · cutSum (weight 12 branch16), (weight 4 branch10), (weight 12 branch3), (weight 27 branch1), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hvc9), (weight 6 hqb), (weight 2 hqov)
                            · cutSum (weight 12 branch13), (weight 8 branch10), (weight 9 branch8), (weight 3 branch7), (weight 12 branch3), (weight 12 he), (weight 6 hreserve1), (weight 12 hcap), (weight 9 hf9), (weight 3 hv9), (weight 12 hqb), (weight 4 hqov)
                          · cutSum (weight 6 branch12), (weight 4 branch10), (weight 12 branch8), (weight 6 branch3), (weight 3 branch1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 6 hqb), (weight 2 hqov)
                        · cutSum (weight 2 branch11), (weight 4 branch8), (weight 6 branch3), branch1, (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb)
                    · cutSum (weight 4 branch9), branch3, hgu
        · apply splitInteger g (0) <;> intro branch4
          · cutSum (weight 4 branch4), branch3, hgl
          · apply splitInteger m4 (12) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 11 branch3), (weight 10 branch0), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqb), (weight 4 hqfinal), (weight 4 hcc), (weight 3 surplus)
            · apply splitInteger n4 (26) <;> intro branch6
              · apply splitInteger t0 (191) <;> intro branch7
                · apply splitInteger c (3) <;> intro branch8
                  · apply splitInteger d (5) <;> intro branch9
                    · apply splitInteger m4 (14) <;> intro branch10
                      · apply splitInteger n1 (29) <;> intro branch11
                        · apply splitInteger vertices (50) <;> intro branch12
                          · cutSum (weight 4 branch12), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                          · apply splitInteger vertices (51) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                            · cutSum (weight 2 branch13), branch10, branch9, branch7, (weight 3 branch1), hreserve0, hvc4
                        · cutSum (weight 8 branch11), (weight 2 branch7), (weight 10 branch6), (weight 17 branch3), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 hm9), (weight 8 hqb), (weight 6 hqov), (weight 2 hca), (weight 5 surplus)
                      · apply splitInteger n4 (25) <;> intro branch11
                        · cutSum (weight 4 branch11), branch3, branch1, (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb), (weight 2 hqov), surplus
                        · apply splitInteger d (4) <;> intro branch12
                          · apply splitInteger m4 (15) <;> intro branch13
                            · apply splitInteger n1 (28) <;> intro branch14
                              · apply splitInteger q1 (38) <;> intro branch15
                                · cutSum (weight 4 branch15), (weight 4 branch14), (weight 4 branch13), (weight 5 branch3), (weight 6 branch0), (weight 2 hreserve1), (weight 4 hf4), surplus
                                · apply splitInteger vertices (50) <;> intro branch16
                                  · cutSum (weight 4 branch16), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
                                  · apply splitInteger vertices (51) <;> intro branch17
                                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))
                                    · cutSum branch17, branch14, branch13, branch12, hv4
                              · cutSum (weight 2 branch14), (weight 2 branch11), (weight 2 branch10), (weight 3 branch3), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb), surplus
                            · cutSum (weight 2 branch13), (weight 2 branch11), branch3, branch1, (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqb), surplus
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch10), branch3, branch0, (weight 2 hc1), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hqb), (weight 2 hcc), surplus
                    · cutSum (weight 82 branch9), (weight 40 branch7), (weight 53 branch3), (weight 60 hc1), (weight 60 he), (weight 22 hreserve0), (weight 30 hreserve1), (weight 60 hcap), (weight 22 hcopyR9), (weight 60 hqb), (weight 20 hqov), (weight 40 hca), (weight 16 hcc), (weight 39 surplus)
                  · cutSum (weight 12 branch8), (weight 9 branch0), (weight 2 hc1), (weight 6 he), (weight 2 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 2 hm9), (weight 6 hqb), (weight 2 hqov), (weight 4 hcc), (weight 4 surplus)
                · cutSum (weight 4 branch7), (weight 8 branch6), branch3, (weight 2 branch0), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf9), (weight 4 hqb), (weight 4 hqov), surplus
              · cutSum (weight 4 branch6), (weight 11 branch3), (weight 10 branch0), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 4 hqb), (weight 4 hcc), (weight 3 surplus)
  · apply splitInteger g (0) <;> intro branch1
    · apply splitInteger vertices (45) <;> intro branch2
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · cutSum (weight 10 branch3), (weight 20 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 5 hgl), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 zc), surplus
        · apply splitInteger p (38) <;> intro branch4
          · apply splitInteger c (-1) <;> intro branch5
            · cutSum branch5, zc
            · apply splitInteger c (0) <;> intro branch6
              · apply splitInteger vertices (46) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))
                · cutSum (weight 2 branch7), (weight 5 branch6), (weight 2 branch3), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
              · cutSum branch6, (weight 4 branch1), hgl
          · cutSum (weight 5 branch4), (weight 2 branch3), (weight 2 branch2), (weight 20 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 5 hgl), hl4, (weight 2 hv9), (weight 2 hqb)
    · apply splitInteger m4 (12) <;> intro branch2
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger vertices (47) <;> intro branch4
          · apply splitInteger c (1) <;> intro branch5
            · apply splitInteger vertices (46) <;> intro branch6
              · apply splitInteger p (38) <;> intro branch7
                · cutSum (weight 8 branch7), (weight 4 branch6), (weight 20 branch1), (weight 5 hgu), (weight 4 hphys), surplus
                · cutSum (weight 10 branch7), (weight 5 branch5), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 20 branch1), (weight 5 hgu), surplus
                · apply splitInteger t0 (192) <;> intro branch8
                  · cutSum (weight 2 branch8), (weight 2 branch7), branch5, (weight 2 branch2), (weight 2 branch0), (weight 2 hreserve0), hl4
                  · apply splitInteger m4 (11) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 4 branch7), (weight 3 branch5), branch0, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb), (weight 2 hqfinal)
                    · apply splitInteger n0 (46) <;> intro branch10
                      · apply splitInteger n1 (30) <;> intro branch11
                        · apply splitInteger n0 (45) <;> intro branch12
                          · cutSum (weight 6 branch12), (weight 8 branch8), (weight 6 branch7), (weight 2 branch6), (weight 17 branch5), (weight 6 hc1), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 3 hl9), (weight 2 hv9), (weight 8 hqb), (weight 8 hqfinal)
                          · apply splitInteger p (38) <;> intro branch13
                            · apply splitInteger c (0) <;> intro branch14
                              · cutSum branch14, branch11, hc1
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                            · cutSum (weight 9 branch13), (weight 2 branch12), (weight 2 branch11), (weight 4 branch6), (weight 4 branch5), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                        · cutSum (weight 6 branch11), (weight 6 branch10), (weight 8 branch8), (weight 6 branch7), (weight 2 branch6), (weight 11 branch5), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 3 hl9), (weight 2 hv9), (weight 8 hqb), (weight 8 hqfinal)
                      · apply splitInteger n1 (31) <;> intro branch11
                        · apply splitInteger p (38) <;> intro branch12
                          · apply splitInteger c (0) <;> intro branch13
                            · cutSum (weight 8 branch13), (weight 4 branch9), (weight 4 branch8), (weight 3 branch7), branch6, (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb)
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                          · cutSum (weight 9 branch12), (weight 2 branch10), (weight 2 branch6), (weight 2 branch5), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
                        · cutSum (weight 2 branch11), (weight 2 branch7), (weight 3 branch5), (weight 5 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal)
            · apply splitInteger p (38) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 5 branch5), (weight 4 branch4), (weight 4 hphys), surplus
              · apply splitInteger vertices (45) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 21 branch5), (weight 16 branch2), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 hf4), (weight 8 hl9), (weight 4 hphys), (weight 16 hqb), (weight 16 hqfinal), (weight 9 surplus)
                · cutSum (weight 4 branch7), (weight 10 branch6), branch3, (weight 4 branch2), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqb), (weight 4 hqfinal), surplus
          · apply splitInteger dd (123) <;> intro branch5
            · apply splitInteger c (1) <;> intro branch6
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 20 branch1), (weight 5 hgu), surplus
                · cutSum (weight 2 branch7), (weight 5 branch6), (weight 2 branch4), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
              · cutSum (weight 5 branch6), (weight 4 branch5), surplus
            · apply splitInteger p (38) <;> intro branch6
              · apply splitInteger c (1) <;> intro branch7
                · cutSum (weight 5 branch7), (weight 4 branch5), branch0, (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf9), hl4, (weight 2 hqb)
                · apply splitInteger vertices (48) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                  · cutSum (weight 2 branch8), (weight 2 branch5), (weight 3 branch3), (weight 2 branch2), (weight 5 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb), (weight 2 hqfinal)
              · cutSum (weight 10 branch6), (weight 4 branch4), branch3, (weight 4 branch2), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqb), (weight 4 hqfinal), surplus
        · cutSum (weight 2 branch3), (weight 2 branch2), branch0, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb), (weight 2 hqfinal), surplus
      · apply splitInteger c (3) <;> intro branch3
        · apply splitInteger n4 (26) <;> intro branch4
          · apply splitInteger vertices (47) <;> intro branch5
            · apply splitInteger p (38) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 5 branch4), (weight 5 hc4), (weight 4 hphys), surplus
              · apply splitInteger c (2) <;> intro branch7
                · cutSum (weight 5 branch7), (weight 10 branch6), (weight 8 branch4), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqov), surplus
                · apply splitInteger t0 (192) <;> intro branch8
                  · apply splitInteger m4 (14) <;> intro branch9
                    · cutSum (weight 4 branch9), (weight 4 branch8), (weight 3 branch7), (weight 4 branch6), (weight 4 hreserve0), (weight 2 hl4), surplus
                    · cutSum (weight 4 branch9), (weight 3 branch7), (weight 3 branch6), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 6 hqb), (weight 2 hqov), (weight 3 surplus)
                  · cutSum (weight 4 branch8), (weight 5 branch7), (weight 4 branch4), (weight 8 he), (weight 4 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 4 hf4), (weight 4 hf9), (weight 2 hl9), (weight 8 hqb), (weight 4 hqov), (weight 3 surplus)
            · apply splitInteger vertices (48) <;> intro branch6
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), (weight 5 hc4), surplus
                · apply splitInteger c (2) <;> intro branch8
                  · apply splitInteger p (38) <;> intro branch9
                    · apply splitInteger c (1) <;> intro branch10
                      · cutSum branch10, branch4, hc4
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                    · cutSum (weight 9 branch9), (weight 4 branch8), (weight 4 branch5), (weight 4 branch4), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqb), (weight 2 hqov)
                  · apply splitInteger p (38) <;> intro branch9
                    · cutSum (weight 8 branch9), (weight 5 branch8), (weight 4 branch6), (weight 4 hphys), surplus
                    · cutSum (weight 19 branch9), (weight 8 branch5), (weight 5 branch3), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hl9), (weight 4 hv4), (weight 2 hvc9), (weight 6 hqb), (weight 2 hqov), surplus
              · apply splitInteger c (2) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 4 branch6), (weight 4 branch4), (weight 9 branch0), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqb), (weight 2 hqov)
                · apply splitInteger m4 (15) <;> intro branch8
                  · apply splitInteger n4 (25) <;> intro branch9
                    · cutSum (weight 3 branch9), branch8, hqov
                    · apply splitInteger n0 (43) <;> intro branch10
                      · apply splitInteger n1 (28) <;> intro branch11
                        · apply splitInteger n0 (42) <;> intro branch12
                          · apply splitInteger t0 (191) <;> intro branch13
                            · apply splitInteger m4 (14) <;> intro branch14
                              · cutSum (weight 4 branch14), (weight 4 branch13), (weight 3 branch7), (weight 4 branch0), (weight 4 hreserve0), (weight 2 hl4), surplus
                              · apply splitInteger t0 (190) <;> intro branch15
                                · cutSum (weight 4 branch15), (weight 4 branch8), (weight 3 branch7), (weight 4 branch0), (weight 4 hreserve0), (weight 2 hl4), surplus
                                · cutSum (weight 36 branch15), (weight 40 branch14), (weight 36 branch12), (weight 40 branch9), (weight 8 branch6), (weight 53 branch3), (weight 40 hc1), (weight 40 he), (weight 4 hreserve0), (weight 20 hreserve1), (weight 40 hcap), (weight 18 hl9), (weight 4 hvc9), (weight 40 hqb), (weight 9 surplus)
                            · cutSum (weight 16 branch13), (weight 12 branch12), (weight 4 branch6), (weight 32 branch4), (weight 19 branch3), (weight 12 hc1), (weight 16 he), (weight 8 hreserve1), (weight 16 hcap), (weight 6 hl9), (weight 4 hv9), (weight 16 hqb), (weight 16 hqov), (weight 3 surplus)
                          · apply splitInteger p (38) <;> intro branch13
                            · apply splitInteger vertices (49) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                              · cutSum (weight 4 branch14), (weight 2 branch12), (weight 2 branch11), (weight 2 branch9), (weight 2 branch3), (weight 9 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                            · cutSum (weight 27 branch13), (weight 4 branch12), (weight 2 branch11), (weight 12 branch6), (weight 6 branch3), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hv4), (weight 4 hv9), (weight 2 hvc9), (weight 6 hqb), (weight 2 hqov)
                        · apply splitInteger t0 (191) <;> intro branch12
                          · cutSum (weight 4 branch12), (weight 4 branch11), (weight 4 branch9), (weight 9 branch7), (weight 6 branch0), (weight 4 he), (weight 8 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hm9), (weight 2 hl4), (weight 4 hqb), (weight 3 surplus)
                          · cutSum (weight 36 branch12), (weight 40 branch11), (weight 36 branch10), (weight 8 branch6), (weight 80 branch4), (weight 13 branch3), (weight 40 he), (weight 4 hreserve0), (weight 20 hreserve1), (weight 40 hcap), (weight 18 hl9), (weight 4 hvc9), (weight 40 hqb), (weight 40 hqov), (weight 9 surplus)
                      · apply splitInteger p (38) <;> intro branch11
                        · apply splitInteger vertices (49) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))))
                          · cutSum (weight 4 branch12), branch10, branch4, (weight 2 branch3), (weight 9 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, (weight 2 hqb), hqov
                        · cutSum (weight 9 branch11), branch10, (weight 4 branch6), branch4, (weight 2 branch3), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hv4, hv9, hvc9, (weight 2 hqb), hqov
                  · cutSum (weight 4 branch8), (weight 3 branch7), (weight 3 branch0), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hm9), (weight 6 hqb), (weight 2 hqov), (weight 3 surplus)
          · apply splitInteger vertices (46) <;> intro branch5
            · apply splitInteger p (38) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 20 branch1), (weight 5 hgu), (weight 4 hphys), surplus
              · cutSum (weight 25 branch6), (weight 18 branch4), (weight 8 branch2), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 7 surplus)
            · apply splitInteger c (1) <;> intro branch6
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 20 branch1), (weight 5 hgu), surplus
                · apply splitInteger t0 (191) <;> intro branch8
                  · apply splitInteger m4 (13) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch8), (weight 2 branch7), branch6, (weight 2 branch0), (weight 2 hreserve0), hl4
                    · cutSum (weight 2 branch9), (weight 2 branch7), (weight 5 branch6), (weight 2 branch4), (weight 5 branch0), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                  · apply splitInteger n0 (45) <;> intro branch9
                    · cutSum (weight 6 branch9), (weight 8 branch8), (weight 6 branch7), (weight 17 branch6), (weight 2 branch5), (weight 8 branch4), (weight 8 branch2), (weight 6 hc1), (weight 8 he), (weight 4 hreserve1), (weight 8 hcap), (weight 3 hl9), (weight 2 hv9), (weight 8 hqb)
                    · apply splitInteger n1 (30) <;> intro branch10
                      · apply splitInteger p (38) <;> intro branch11
                        · apply splitInteger c (0) <;> intro branch12
                          · cutSum branch12, branch10, hc1
                          · apply splitInteger vertices (47) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                            · cutSum (weight 4 branch13), (weight 2 branch10), (weight 2 branch9), (weight 2 branch6), (weight 2 branch4), (weight 9 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                        · cutSum (weight 9 branch11), (weight 2 branch9), (weight 2 branch6), (weight 2 branch5), (weight 2 branch4), (weight 2 branch2), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), (weight 2 hv9), (weight 2 hqb)
                      · cutSum (weight 2 branch10), (weight 2 branch7), (weight 3 branch6), (weight 2 branch4), (weight 2 branch2), (weight 5 branch0), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
              · apply splitInteger vertices (48) <;> intro branch7
                · apply splitInteger dd (123) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 5 branch6), surplus
                  · apply splitInteger p (38) <;> intro branch9
                    · apply splitInteger c (2) <;> intro branch10
                      · apply splitInteger vertices (47) <;> intro branch11
                        · cutSum branch11, (weight 2 branch9), branch8, hphys
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                      · cutSum (weight 5 branch10), (weight 8 branch9), (weight 4 branch7), (weight 4 hphys), surplus
                    · cutSum (weight 21 branch9), (weight 8 branch5), (weight 10 branch4), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 2 hf4), (weight 5 hl9), (weight 8 hv4), (weight 10 hqb), (weight 3 surplus)
                · cutSum (weight 8 branch7), (weight 10 branch4), (weight 21 branch0), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 2 hf4), (weight 5 hl9), (weight 8 hv4), (weight 10 hqb), (weight 3 surplus)
        · cutSum (weight 5 branch3), (weight 3 branch0), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hl9), (weight 6 hqb), (weight 2 hqov), (weight 3 surplus)

theorem case21010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 5 branch3), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 2 hp1), (weight 5 large)
        · cutSum (weight 5 branch3), (weight 4 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
      · apply splitInteger dd (121) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 2 hp1), (weight 5 large)
          · cutSum (weight 5 branch4), (weight 4 branch3), hgl, (weight 4 hI)
        · apply splitInteger t0 (194) <;> intro branch4
          · apply splitInteger m4 (10) <;> intro branch5
            · cutSum (weight 2 branch5), (weight 2 branch4), (weight 2 branch3), branch1, (weight 2 hreserve0), hl4, (weight 2 large)
            · apply splitInteger t0 (192) <;> intro branch6
              · cutSum (weight 2 branch6), (weight 4 branch3), (weight 8 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, hl9, (weight 2 hqb), (weight 7 large)
              · apply splitInteger q1 (35) <;> intro branch7
                · cutSum (weight 2 branch7), hreserve1, (weight 2 zd), large
                · cutSum (weight 2 branch7), (weight 2 branch3), (weight 5 branch1), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 4 large)
          · cutSum (weight 4 branch4), (weight 3 branch3), branch2, (weight 4 branch1), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb), (weight 4 hqfinal)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · apply splitInteger p (40) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 25 branch1), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (35) <;> intro branch4
          · cutSum (weight 6 branch4), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
          · cutSum (weight 10 branch4), (weight 8 branch3), (weight 3 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 4 hqb), (weight 2 hcd), surplus
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger n1 (32) <;> intro branch5
            · apply splitInteger m4 (11) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 4 branch5), (weight 9 branch4), (weight 7 branch3), (weight 4 branch1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hf4, (weight 7 hv4), (weight 4 hqb), (weight 4 hqfinal), (weight 4 hcd)
              · apply splitInteger n1 (31) <;> intro branch7
                · apply splitInteger m4 (12) <;> intro branch8
                  · cutSum (weight 4 branch8), (weight 4 branch7), (weight 9 branch4), (weight 7 branch3), (weight 8 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hf4, (weight 7 hv4), (weight 4 hqb), (weight 4 hcd)
                  · apply splitInteger t0 (190) <;> intro branch9
                    · apply splitInteger n0 (46) <;> intro branch10
                      · cutSum (weight 8 branch10), (weight 18 branch4), (weight 31 branch1), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), hm9, (weight 4 hl4), (weight 3 hl9), (weight 8 hqb), hcd
                      · apply splitInteger q1 (34) <;> intro branch11
                        · cutSum (weight 2 branch11), branch2, hreserve1, (weight 2 zd)
                        · apply splitInteger c (-1) <;> intro branch12
                          · cutSum branch12, zc
                          · apply splitInteger vertices (48) <;> intro branch13
                            · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                            · cutSum (weight 8 branch13), (weight 2 branch10), (weight 4 branch9), (weight 21 branch2), (weight 6 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 6 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc4), (weight 2 hvc9), (weight 2 hqb)
                    · cutSum (weight 4 branch9), (weight 4 branch8), (weight 3 branch4), branch3, (weight 8 branch1), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb)
                · apply splitInteger t0 (191) <;> intro branch8
                  · apply splitInteger q1 (34) <;> intro branch9
                    · cutSum (weight 2 branch9), branch2, hreserve1, (weight 2 zd)
                    · apply splitInteger c (-1) <;> intro branch10
                      · cutSum branch10, zc
                      · apply splitInteger vertices (48) <;> intro branch11
                        · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                        · cutSum (weight 6 branch11), (weight 2 branch8), (weight 2 branch7), (weight 2 branch4), (weight 11 branch2), (weight 4 branch1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc4), hvc9, (weight 2 hqb), hcd
                  · cutSum (weight 4 branch8), (weight 4 branch6), (weight 3 branch4), branch3, (weight 8 branch1), (weight 4 hc4), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb)
            · apply splitInteger n0 (48) <;> intro branch6
              · cutSum (weight 8 branch6), (weight 8 branch5), (weight 18 branch4), (weight 23 branch1), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), hm9, (weight 4 hl4), (weight 3 hl9), (weight 8 hqb), hcd
              · apply splitInteger t0 (192) <;> intro branch7
                · apply splitInteger q1 (34) <;> intro branch8
                  · cutSum (weight 2 branch8), branch2, hreserve1, (weight 2 zd)
                  · apply splitInteger c (-1) <;> intro branch9
                    · cutSum branch9, zc
                    · apply splitInteger vertices (48) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                      · cutSum (weight 8 branch10), (weight 4 branch7), (weight 2 branch6), (weight 2 branch5), (weight 21 branch2), (weight 4 branch1), (weight 2 hc4), (weight 2 he), (weight 6 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc4), (weight 2 hvc9), (weight 2 hqb)
                · cutSum (weight 4 branch7), (weight 3 branch4), branch3, (weight 4 branch1), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb), (weight 4 hqfinal)
    · apply splitInteger vertices (48) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 branch1), (weight 8 branch0), (weight 4 hphys), surplus
      · apply splitInteger p (36) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 7 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
        · apply splitInteger dd (122) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch1), surplus
          · apply splitInteger c (1) <;> intro branch5
            · cutSum (weight 8 branch5), (weight 9 branch4), (weight 3 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hf4, (weight 2 hm9), (weight 3 hv4), (weight 4 hqb), (weight 2 hcd)
            · cutSum (weight 7 branch5), (weight 6 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
  · apply splitInteger c (0) <;> intro branch1
    · apply splitInteger vertices (45) <;> intro branch2
      · apply splitInteger p (38) <;> intro branch3
        · cutSum (weight 8 branch3), (weight 4 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · cutSum (weight 10 branch3), (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
      · apply splitInteger dd (121) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 zc), surplus
        · apply splitInteger p (38) <;> intro branch4
          · apply splitInteger c (-1) <;> intro branch5
            · cutSum branch5, zc
            · apply splitInteger vertices (46) <;> intro branch6
              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))
              · cutSum (weight 2 branch6), (weight 2 branch3), (weight 5 branch1), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
          · cutSum (weight 5 branch4), (weight 2 branch3), (weight 2 branch2), (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl4, (weight 2 hv9), (weight 2 hqb)
    · apply splitInteger p (39) <;> intro branch2
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger p (38) <;> intro branch5
            · apply splitInteger vertices (46) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 8 branch5), (weight 5 branch1), (weight 4 hphys), surplus
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch1), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch1, hgl
                  · apply splitInteger t0 (192) <;> intro branch9
                    · apply splitInteger m4 (12) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch7), branch4, (weight 2 branch0), (weight 2 hreserve0), hl4
                      · apply splitInteger t0 (191) <;> intro branch11
                        · apply splitInteger m4 (13) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch7), branch4, (weight 2 branch0), (weight 2 hreserve0), hl4
                          · cutSum (weight 2 branch12), (weight 2 branch7), (weight 7 branch4), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                        · apply splitInteger n0 (45) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch10), (weight 2 branch7), branch5, (weight 7 branch4), (weight 2 hc1), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb)
                          · apply splitInteger n1 (30) <;> intro branch13
                            · apply splitInteger vertices (47) <;> intro branch14
                              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                              · cutSum (weight 4 branch14), (weight 2 branch13), (weight 2 branch12), (weight 4 branch4), (weight 9 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                            · cutSum (weight 2 branch13), (weight 2 branch10), (weight 2 branch7), (weight 5 branch4), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                    · apply splitInteger vertices (47) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch4), (weight 3 branch0), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
            · cutSum (weight 10 branch5), (weight 5 branch4), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
          · apply splitInteger p (38) <;> intro branch5
            · apply splitInteger vertices (47) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 8 branch5), (weight 5 branch4), (weight 4 hphys), surplus
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger vertices (48) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                    · cutSum (weight 8 branch9), (weight 3 branch3), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 4 hqb), (weight 2 hcd), surplus
            · apply splitInteger vertices (45) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), (weight 8 branch2), (weight 4 hphys), surplus
              · apply splitInteger dd (123) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch4), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch4, hgl
                  · apply splitInteger m4 (12) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 4 branch7), branch5, (weight 3 branch3), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb), (weight 2 hqfinal)
                    · apply splitInteger m4 (13) <;> intro branch10
                      · apply splitInteger n4 (26) <;> intro branch11
                        · cutSum (weight 3 branch11), branch10, hqov
                        · cutSum (weight 2 branch11), (weight 4 branch7), branch5, (weight 3 branch3), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                      · cutSum (weight 4 branch10), (weight 6 branch7), (weight 15 branch5), (weight 15 branch3), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 zd), (weight 3 hl9), (weight 6 hqb), (weight 2 hqov)
        · cutSum (weight 12 branch3), (weight 5 branch2), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 6 hqb), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
      · cutSum (weight 25 branch2), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 7 surplus)

theorem case21100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (39) <;> intro branch0
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger vertices (43) <;> intro branch2
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 5 branch3), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 2 hp1), (weight 5 large)
        · cutSum (weight 5 branch3), (weight 4 branch2), (weight 8 branch0), hgl, (weight 4 hI), (weight 4 hphys)
      · apply splitInteger dd (121) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 2 hp1), (weight 5 large)
          · cutSum (weight 5 branch4), (weight 4 branch3), hgl, (weight 4 hI)
        · apply splitInteger t0 (194) <;> intro branch4
          · apply splitInteger m4 (10) <;> intro branch5
            · cutSum (weight 2 branch5), (weight 2 branch4), (weight 2 branch3), branch1, (weight 2 hreserve0), hl4, (weight 2 large)
            · apply splitInteger t0 (192) <;> intro branch6
              · cutSum (weight 2 branch6), (weight 4 branch3), (weight 8 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 4 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl4, hl9, (weight 2 hqb), (weight 7 large)
              · apply splitInteger q1 (35) <;> intro branch7
                · cutSum (weight 2 branch7), hreserve1, (weight 2 zd), large
                · cutSum (weight 2 branch7), (weight 2 branch3), (weight 5 branch1), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 4 large)
          · cutSum (weight 4 branch4), (weight 3 branch3), branch2, (weight 4 branch1), (weight 4 he), (weight 2 hreserve1), (weight 4 hcap), (weight 3 hf9), hv9, (weight 4 hqb), (weight 4 hqfinal)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · apply splitInteger p (40) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal)
      · cutSum (weight 13 branch2), (weight 16 branch1), hgl, (weight 4 outside)
    · cutSum (weight 25 branch1), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (37) <;> intro branch0
  · apply splitInteger vertices (48) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · cutSum (weight 8 branch2), (weight 4 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger c (0) <;> intro branch3
        · apply splitInteger vertices (47) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
        · cutSum (weight 5 branch3), (weight 4 branch1), (weight 8 branch0), (weight 4 hphys), surplus
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger vertices (49) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch2), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger p (35) <;> intro branch4
          · cutSum (weight 6 branch4), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 4 hqb), (weight 2 hcb), (weight 3 surplus)
          · apply splitInteger c (0) <;> intro branch5
            · cutSum (weight 3 branch5), (weight 10 branch4), (weight 8 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hvc9), (weight 4 hqb), (weight 2 hcb), surplus
            · cutSum (weight 7 branch5), (weight 6 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 4 hqb), (weight 2 hcb), (weight 3 surplus)
      · apply splitInteger dd (122) <;> intro branch3
        · cutSum (weight 6 branch3), (weight 25 branch2), (weight 20 branch1), (weight 10 hc4), (weight 10 he), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 5 hv4), (weight 5 hv9), (weight 5 hvc9), (weight 10 hqb), (weight 5 hcb), (weight 4 surplus)
        · apply splitInteger c (1) <;> intro branch4
          · cutSum (weight 16 branch4), (weight 18 branch3), (weight 6 branch1), (weight 8 hc4), (weight 8 he), (weight 8 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 4 hf4), (weight 4 hf9), hm9, (weight 3 hvc9), (weight 8 hqb), (weight 4 hcb)
          · cutSum (weight 7 branch4), (weight 6 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 4 hqb), (weight 2 hcb), (weight 3 surplus)
  · apply splitInteger c (1) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · apply splitInteger vertices (45) <;> intro branch3
        · apply splitInteger p (38) <;> intro branch4
          · cutSum (weight 8 branch4), (weight 4 branch3), (weight 5 zc), (weight 4 hphys), surplus
          · cutSum (weight 10 branch4), (weight 5 branch2), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger p (38) <;> intro branch5
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (46) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))
                · cutSum (weight 2 branch7), (weight 2 branch4), (weight 5 branch2), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
            · cutSum (weight 5 branch5), (weight 2 branch4), (weight 2 branch3), (weight 5 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
      · apply splitInteger p (38) <;> intro branch3
        · apply splitInteger vertices (46) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 branch2), (weight 4 hphys), surplus
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), surplus
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch2, hgl
              · apply splitInteger t0 (192) <;> intro branch7
                · apply splitInteger m4 (12) <;> intro branch8
                  · cutSum (weight 2 branch8), (weight 2 branch7), (weight 2 branch5), branch1, (weight 2 branch0), (weight 2 hreserve0), hl4
                  · apply splitInteger t0 (191) <;> intro branch9
                    · apply splitInteger m4 (13) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch5), branch1, (weight 2 branch0), (weight 2 hreserve0), hl4
                      · cutSum (weight 2 branch10), (weight 2 branch5), (weight 7 branch1), (weight 5 branch0), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                    · apply splitInteger n0 (45) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch8), (weight 2 branch5), branch3, (weight 7 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb)
                      · apply splitInteger n1 (30) <;> intro branch11
                        · apply splitInteger vertices (47) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                          · cutSum (weight 4 branch12), (weight 2 branch11), (weight 2 branch10), (weight 4 branch1), (weight 9 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                        · cutSum (weight 2 branch11), (weight 2 branch8), (weight 2 branch5), (weight 5 branch1), (weight 5 branch0), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                · apply splitInteger n1 (30) <;> intro branch8
                  · apply splitInteger vertices (47) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                    · cutSum (weight 3 branch9), branch8, branch7, (weight 2 branch5), (weight 4 branch1), (weight 2 branch0), (weight 2 hc4), (weight 2 he), hreserve0, hreserve1, (weight 2 hcap), hv4, (weight 2 hv9), (weight 2 hqb), hcb
                  · apply splitInteger n0 (46) <;> intro branch9
                    · cutSum (weight 2 branch9), (weight 2 branch8), (weight 2 branch7), (weight 2 branch5), branch3, (weight 3 branch1), (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb), (weight 2 hqfinal)
                    · apply splitInteger vertices (47) <;> intro branch10
                      · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                      · cutSum (weight 2 branch10), (weight 2 branch7), (weight 2 branch1), (weight 3 branch0), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
        · cutSum (weight 10 branch3), (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
    · apply splitInteger p (39) <;> intro branch2
      · apply splitInteger c (2) <;> intro branch3
        · apply splitInteger p (38) <;> intro branch4
          · apply splitInteger vertices (47) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch4), (weight 5 branch1), (weight 4 hphys), surplus
            · apply splitInteger dd (123) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch1), surplus
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch1, hgl
                · apply splitInteger vertices (48) <;> intro branch8
                  · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                  · cutSum (weight 8 branch8), (weight 3 branch3), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hvc9), (weight 4 hqb), (weight 2 hcb), surplus
          · apply splitInteger vertices (45) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 8 branch2), (weight 5 branch1), (weight 4 hphys), surplus
            · apply splitInteger dd (123) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch1), surplus
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch1, hgl
                · apply splitInteger m4 (12) <;> intro branch8
                  · cutSum (weight 2 branch8), (weight 4 branch6), branch4, (weight 3 branch3), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb), (weight 2 hqfinal)
                  · apply splitInteger m4 (13) <;> intro branch9
                    · apply splitInteger n4 (26) <;> intro branch10
                      · cutSum (weight 3 branch10), branch9, hqov
                      · cutSum (weight 2 branch10), (weight 4 branch6), branch4, (weight 3 branch3), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                    · cutSum (weight 4 branch9), (weight 6 branch6), (weight 15 branch4), (weight 15 branch3), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 zd), (weight 3 hl9), (weight 6 hqb), (weight 2 hqov)
        · cutSum (weight 12 branch3), (weight 5 branch2), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hf4), (weight 2 hf9), (weight 4 hm9), (weight 6 hqb), (weight 2 hqov), (weight 2 hcb), (weight 4 surplus)
      · cutSum (weight 25 branch2), (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 7 surplus)

theorem case21110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  apply splitInteger p (40) <;> intro branch0
  · apply splitInteger c (2) <;> intro branch1
    · apply splitInteger p (39) <;> intro branch2
      · apply splitInteger c (1) <;> intro branch3
        · apply splitInteger c (0) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb), (weight 2 hqfinal), (weight 2 hp1), (weight 5 large)
          · apply splitInteger vertices (43) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch2), hgl, (weight 4 hI), (weight 4 hphys)
            · apply splitInteger dd (121) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), hgl, (weight 4 hI)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch4, hgl
                · apply splitInteger t0 (192) <;> intro branch8
                  · cutSum (weight 8 branch8), (weight 18 branch7), (weight 5 branch6), (weight 8 hc1), (weight 8 hc4), (weight 8 he), (weight 16 hreserve0), (weight 4 hreserve1), (weight 8 hcap), (weight 8 zd), (weight 11 hI), (weight 4 hl4), (weight 4 hl9), (weight 8 hqb), (weight 7 outside)
                  · apply splitInteger q1 (35) <;> intro branch9
                    · cutSum (weight 2 branch9), hreserve1, (weight 2 zd), large
                    · cutSum (weight 2 branch9), (weight 3 branch7), (weight 2 hc1), (weight 2 he), (weight 2 hreserve0), (weight 2 hcap), (weight 2 hI), hl9, (weight 2 hqb), (weight 2 hqfinal), outside
        · cutSum (weight 13 branch3), (weight 16 branch2), hgl, (weight 4 outside)
      · cutSum (weight 10 branch2), (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case21111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (38) <;> intro branch0
  · apply splitInteger p (37) <;> intro branch1
    · apply splitInteger c (0) <;> intro branch2
      · apply splitInteger p (36) <;> intro branch3
        · apply splitInteger vertices (49) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch3), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger p (35) <;> intro branch5
            · cutSum (weight 6 branch5), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
            · cutSum (weight 10 branch5), (weight 8 branch4), (weight 3 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 4 hqb), (weight 2 hcd), surplus
        · apply splitInteger vertices (47) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
          · apply splitInteger dd (121) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 zc), surplus
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (48) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))
                · cutSum (weight 4 branch7), (weight 2 branch5), (weight 5 branch3), (weight 4 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), hvc9, (weight 2 hqb), hcd
      · apply splitInteger vertices (48) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 8 branch1), (weight 4 hphys), surplus
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger p (36) <;> intro branch5
            · cutSum (weight 6 branch5), (weight 7 branch2), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
            · apply splitInteger dd (122) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch2), surplus
              · cutSum (weight 9 branch6), (weight 8 branch4), (weight 3 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hf4, (weight 2 hm9), (weight 3 hv4), (weight 4 hqb), (weight 2 hcd)
          · cutSum (weight 7 branch4), (weight 6 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 4 hqb), (weight 2 hcd), (weight 3 surplus)
    · apply splitInteger c (1) <;> intro branch2
      · apply splitInteger vertices (45) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
        · apply splitInteger dd (121) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 zc), surplus
          · apply splitInteger c (0) <;> intro branch5
            · apply splitInteger c (-1) <;> intro branch6
              · cutSum branch6, zc
              · apply splitInteger vertices (46) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))
                · cutSum (weight 2 branch7), (weight 5 branch5), (weight 2 branch4), (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqb)
            · apply splitInteger vertices (46) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch5), (weight 8 branch0), (weight 4 hphys), surplus
              · apply splitInteger dd (122) <;> intro branch7
                · cutSum (weight 4 branch7), (weight 5 branch5), surplus
                · apply splitInteger g (0) <;> intro branch8
                  · cutSum (weight 4 branch8), branch5, hgl
                  · apply splitInteger t0 (192) <;> intro branch9
                    · apply splitInteger m4 (12) <;> intro branch10
                      · cutSum (weight 2 branch10), (weight 2 branch9), (weight 2 branch7), branch2, (weight 2 branch1), (weight 2 hreserve0), hl4
                      · apply splitInteger m4 (13) <;> intro branch11
                        · apply splitInteger t0 (191) <;> intro branch12
                          · cutSum (weight 2 branch12), (weight 2 branch11), (weight 2 branch7), branch2, (weight 2 branch1), (weight 2 hreserve0), hl4
                          · apply splitInteger n1 (30) <;> intro branch13
                            · apply splitInteger n0 (45) <;> intro branch14
                              · cutSum (weight 2 branch14), (weight 2 branch12), (weight 2 branch10), (weight 2 branch7), (weight 7 branch2), branch0, (weight 2 hc1), (weight 2 hc4), (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb)
                              · apply splitInteger vertices (47) <;> intro branch15
                                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                                · cutSum (weight 4 branch15), (weight 2 branch14), (weight 2 branch13), (weight 4 branch2), (weight 9 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hqb)
                            · cutSum (weight 2 branch13), (weight 2 branch10), (weight 2 branch7), (weight 5 branch2), (weight 5 branch1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                        · cutSum (weight 2 branch11), (weight 2 branch7), (weight 7 branch2), (weight 5 branch1), (weight 2 hc1), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 zd), hl9, (weight 2 hqb)
                    · apply splitInteger n0 (46) <;> intro branch10
                      · apply splitInteger n1 (30) <;> intro branch11
                        · apply splitInteger vertices (47) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                          · cutSum (weight 3 branch12), branch11, branch9, (weight 2 branch7), (weight 4 branch2), (weight 2 branch1), (weight 2 hc4), (weight 2 he), hreserve0, hreserve1, (weight 2 hcap), (weight 2 hv4), hv9, (weight 2 hqb), hcd
                        · cutSum (weight 2 branch11), (weight 2 branch10), (weight 2 branch9), (weight 2 branch7), (weight 3 branch2), branch0, (weight 2 he), hreserve1, (weight 2 hcap), hl9, (weight 2 hqb), (weight 2 hqfinal)
                      · apply splitInteger m4 (11) <;> intro branch11
                        · cutSum (weight 2 branch11), (weight 4 branch7), (weight 3 branch2), branch1, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb), (weight 2 hqfinal)
                        · apply splitInteger vertices (47) <;> intro branch12
                          · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))))))))))
                          · cutSum (weight 2 branch12), (weight 2 branch9), (weight 2 branch2), (weight 3 branch1), (weight 2 he), hreserve1, (weight 2 hcap), (weight 2 hv9), (weight 2 hqb), (weight 2 hqfinal)
      · apply splitInteger vertices (47) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 5 branch2), (weight 8 branch0), (weight 4 hphys), surplus
        · apply splitInteger c (2) <;> intro branch4
          · apply splitInteger dd (123) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch2), surplus
            · apply splitInteger g (0) <;> intro branch6
              · cutSum (weight 4 branch6), branch2, hgl
              · apply splitInteger vertices (48) <;> intro branch7
                · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)))))))))))))
                · cutSum (weight 8 branch7), (weight 3 branch4), (weight 10 branch1), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 4 hqb), (weight 2 hcd), surplus
          · cutSum (weight 12 branch4), (weight 5 branch0), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 6 hqb), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
  · apply splitInteger c (2) <;> intro branch1
    · apply splitInteger vertices (45) <;> intro branch2
      · apply splitInteger c (1) <;> intro branch3
        · cutSum (weight 5 branch3), (weight 10 branch0), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 zd), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), surplus
        · cutSum (weight 5 branch3), (weight 20 branch2), (weight 16 hc1), (weight 16 he), (weight 16 hreserve0), (weight 8 hreserve1), (weight 16 hcap), (weight 16 zd), (weight 8 hl9), (weight 20 hphys), (weight 16 hqb), (weight 16 hqfinal), (weight 9 surplus)
      · apply splitInteger c (1) <;> intro branch3
        · cutSum (weight 5 branch3), (weight 4 branch2), (weight 10 branch0), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hl9), (weight 4 hv4), (weight 4 hqb), surplus
        · apply splitInteger dd (123) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), surplus
          · apply splitInteger g (0) <;> intro branch5
            · cutSum (weight 4 branch5), branch3, hgl
            · apply splitInteger m4 (12) <;> intro branch6
              · cutSum (weight 2 branch6), (weight 4 branch4), (weight 3 branch1), branch0, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb), (weight 2 hqfinal)
              · apply splitInteger m4 (13) <;> intro branch7
                · apply splitInteger p (39) <;> intro branch8
                  · apply splitInteger n4 (26) <;> intro branch9
                    · cutSum (weight 3 branch9), branch7, hqov
                    · cutSum (weight 2 branch9), (weight 4 branch4), (weight 3 branch1), branch0, (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqb)
                  · cutSum (weight 27 branch8), (weight 4 branch6), (weight 12 branch2), (weight 12 branch1), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 hvc9), (weight 6 hqb), (weight 2 hqov)
                · cutSum (weight 4 branch7), (weight 6 branch4), (weight 15 branch1), (weight 15 branch0), (weight 6 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 6 zd), (weight 3 hl9), (weight 6 hqb), (weight 2 hqov)
    · apply splitInteger p (39) <;> intro branch2
      · cutSum (weight 5 branch2), (weight 12 branch1), (weight 2 hc1), (weight 6 he), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 4 hf4), (weight 4 hm9), (weight 6 hqb), (weight 2 hqov), (weight 2 hcd), (weight 4 surplus)
      · cutSum (weight 14 branch2), (weight 3 branch1), (weight 4 hc1), (weight 12 he), (weight 12 hreserve0), (weight 6 hreserve1), (weight 12 hcap), (weight 4 zd), (weight 8 hf4), (weight 6 hl9), (weight 12 hqb), (weight 4 hqov), (weight 5 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end
