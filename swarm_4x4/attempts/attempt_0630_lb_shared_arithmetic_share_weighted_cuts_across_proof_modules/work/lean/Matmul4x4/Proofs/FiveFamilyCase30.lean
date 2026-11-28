import Matmul4x4.Proofs.IntegerCutGroup0
import Matmul4x4.Proofs.IntegerCutGroup1
import Matmul4x4.Proofs.IntegerCutGroup2
import Matmul4x4.Proofs.IntegerCutGroup3
import Matmul4x4.Proofs.IntegerCutGroup4
import Matmul4x4.Proofs.IntegerCutGroup5
import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case30000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger c (1) <;> intro branch3
        · exact cut62 branch3 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he hp0 hqa hr9
        · apply splitInteger vertices (42) <;> intro branch4
          · exact cut35 hgl hI hreserve0 hcap hreserve1 branch4 hphys hl4 hc1 hc4 branch3 zd he hqa hr9
          · apply splitInteger dd (122) <;> intro branch5
            · exact cut13 hgl hI branch5 branch3
            · apply splitInteger g (0) <;> intro branch6
              · exact cut1 hgl branch6 branch3
              · apply splitInteger p (39) <;> intro branch7
                · cutSum branch7, hp0
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · exact cut27 branch2 hI hreserve0 hcap hreserve1 hl4 hv9 hc4 he branch6 branch7 hqa branch9
                  · exact cut37 branch2 hI hreserve0 hcap hreserve1 hl9 hc4 he branch6 hv4 branch8 hqa branch4
      · apply splitInteger p (40) <;> intro branch3
        · exact cut4 outside hgl branch3 branch2
        · exact cut31 branch1 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he branch3 hqa hr9
    · exact cut12 outside hgl branch0 branch1
  · exact cut23 outside hgl hI hreserve0 hcap hreserve1 hl9 hcut3 hl4 hc1 zd he branch0 hr9

theorem case30001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

theorem case30010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger vertices (42) <;> intro branch3
        · apply splitInteger c (1) <;> intro branch4
          · exact cut62 branch4 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he hp0 hqa hr9
          · exact cut35 hgl hI hreserve0 hcap hreserve1 branch3 hphys hl4 hc1 hc4 branch4 zd he hqa hr9
        · apply splitInteger c (1) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 hI), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), (weight 10 hp0)
          · apply splitInteger dd (122) <;> intro branch5
            · exact cut13 hgl hI branch5 branch4
            · apply splitInteger g (0) <;> intro branch6
              · exact cut1 hgl branch6 branch4
              · apply splitInteger p (39) <;> intro branch7
                · cutSum branch7, hp0
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · exact cut27 branch2 hI hreserve0 hcap hreserve1 hl4 hv9 hc4 he branch6 branch7 hqa branch9
                  · exact cut37 branch2 hI hreserve0 hcap hreserve1 hl9 hc4 he branch6 hv4 branch8 hqa branch3
      · apply splitInteger p (40) <;> intro branch3
        · exact cut4 outside hgl branch3 branch2
        · exact cut31 branch1 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he branch3 hqa hr9
    · exact cut12 outside hgl branch0 branch1
  · exact cut23 outside hgl hI hreserve0 hcap hreserve1 hl9 hcut3 hl4 hc1 zd he branch0 hr9

theorem case30011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

theorem case30100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger vertices (42) <;> intro branch3
        · apply splitInteger c (1) <;> intro branch4
          · exact cut62 branch4 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he hp0 hqa hr9
          · exact cut35 hgl hI hreserve0 hcap hreserve1 branch3 hphys hl4 hc1 hc4 branch4 zd he hqa hr9
        · apply splitInteger c (1) <;> intro branch4
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 hI), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), (weight 10 hp0)
          · apply splitInteger dd (122) <;> intro branch5
            · exact cut13 hgl hI branch5 branch4
            · apply splitInteger g (0) <;> intro branch6
              · exact cut1 hgl branch6 branch4
              · apply splitInteger p (39) <;> intro branch7
                · cutSum branch7, hp0
                · apply splitInteger p (40) <;> intro branch8
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · exact cut27 branch2 hI hreserve0 hcap hreserve1 hl4 hv9 hc4 he branch6 branch7 hqa branch9
                  · exact cut37 branch2 hI hreserve0 hcap hreserve1 hl9 hc4 he branch6 hv4 branch8 hqa branch3
      · apply splitInteger p (40) <;> intro branch3
        · exact cut4 outside hgl branch3 branch2
        · exact cut31 branch1 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he branch3 hqa hr9
    · exact cut12 outside hgl branch0 branch1
  · exact cut23 outside hgl hI hreserve0 hcap hreserve1 hl9 hcut3 hl4 hc1 zd he branch0 hr9

theorem case30101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

theorem case30110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hcut3 : 0 ≤ 3*n4+m4+3*q4-93) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (41) <;> intro branch0
  · apply splitInteger c (3) <;> intro branch1
    · apply splitInteger c (2) <;> intro branch2
      · apply splitInteger vertices (42) <;> intro branch3
        · apply splitInteger c (1) <;> intro branch4
          · exact cut62 branch4 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he hp0 hqa hr9
          · exact cut35 hgl hI hreserve0 hcap hreserve1 branch3 hphys hl4 hc1 hc4 branch4 zd he hqa hr9
        · apply splitInteger dd (122) <;> intro branch4
          · apply splitInteger c (1) <;> intro branch5
            · cutSum (weight 5 branch5), (weight 4 branch3), (weight 4 hc4), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 hI), (weight 2 hl9), (weight 4 hv4), (weight 4 hqa), (weight 10 hp0)
            · exact cut13 hgl hI branch4 branch5
          · apply splitInteger g (0) <;> intro branch5
            · cutSum (weight 20 branch5), (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 5 hgl), (weight 2 hf9), hl4, (weight 2 hqa), hp0
            · apply splitInteger p (39) <;> intro branch6
              · cutSum branch6, hp0
              · apply splitInteger p (40) <;> intro branch7
                · apply splitInteger c (1) <;> intro branch8
                  · cutSum (weight 5 branch8), branch6, (weight 4 branch4), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa)
                  · apply splitInteger vertices (43) <;> intro branch9
                    · exact excluded (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))))
                    · exact cut27 branch2 hI hreserve0 hcap hreserve1 hl4 hv9 hc4 he branch5 branch6 hqa branch9
                · cutSum (weight 5 branch7), (weight 2 branch4), (weight 2 branch3), (weight 5 branch2), (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), hl9, (weight 2 hv4), (weight 2 hqa)
      · apply splitInteger p (40) <;> intro branch3
        · exact cut4 outside hgl branch3 branch2
        · exact cut31 branch1 hgl hI hreserve0 hcap hreserve1 hl4 hc1 hc4 zd he branch3 hqa hr9
    · exact cut12 outside hgl branch0 branch1
  · exact cut23 outside hgl hI hreserve0 hcap hreserve1 hl9 hcut3 hl4 hc1 zd he branch0 hr9

theorem case30111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 2 hc4), (weight 2 he), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hf4), hl9, (weight 2 hqa), hp0, surplus

end Matmul4x4.Proofs.FiveFamilyCounts
