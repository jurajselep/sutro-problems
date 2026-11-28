import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case11000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zc : 0 ≤ c) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) (excluded : ¬FamilyInt p c vertices) : False := by
  apply splitInteger p (35) <;> intro branch0
  · apply splitInteger vertices (51) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger dd (121) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 5 zc), surplus
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 4 branch2), (weight 2 branch1), branch0, (weight 2 hc4), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hcc)
        · apply splitInteger vertices (52) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
          · cutSum (weight 2 branch4), branch3, branch0, (weight 2 hc4), (weight 2 hspill), hreserve1, (weight 2 hcap), (weight 2 hv4), (weight 2 hcc), surplus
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
              · exact excluded (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩)
          · cutSum (weight 5 branch4), (weight 4 branch3), (weight 8 branch2), (weight 4 hphys), surplus
        · apply splitInteger c (1) <;> intro branch4
          · apply splitInteger dd (122) <;> intro branch5
            · cutSum (weight 16 branch5), (weight 20 branch3), (weight 45 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 10 hvc9), (weight 10 hqfinal), (weight 4 surplus)
            · apply splitInteger c (0) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 4 branch5), branch0, (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hm9), (weight 2 hqfinal)
              · apply splitInteger g (0) <;> intro branch7
                · cutSum (weight 4 branch7), branch6, hgl
                · apply splitInteger vertices (51) <;> intro branch8
                  · exact excluded (Or.inr (Or.inl ⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩))
                  · cutSum (weight 4 branch8), (weight 4 branch4), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
          · apply splitInteger vertices (51) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 5 branch4), (weight 8 branch2), (weight 4 hphys), surplus
            · apply splitInteger dd (123) <;> intro branch6
              · cutSum (weight 4 branch6), (weight 5 branch4), surplus
              · cutSum (weight 102 branch6), (weight 90 branch5), (weight 40 hc1), (weight 120 hspill), (weight 40 hreserve0), (weight 60 hreserve1), (weight 120 hcap), (weight 35 hm9), (weight 80 hv4), (weight 5 hvc9), (weight 40 hqov), (weight 80 hcc), (weight 32 surplus)
      · cutSum (weight 13 branch2), (weight 4 branch1), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 8 hm9), (weight 2 hvc9), (weight 10 hqfinal), (weight 4 surplus)

theorem case11010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 6 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 3 branch3), (weight 10 branch2), (weight 8 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 2 hcd), surplus
        · cutSum (weight 7 branch3), (weight 6 branch0), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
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

theorem case11100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hv9 : 0 ≤ c+n1+r9+d-vertices-22) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 6 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 3 branch3), (weight 10 branch2), (weight 8 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hv4), (weight 2 hv9), (weight 2 hvc9), (weight 2 hcb), surplus
        · cutSum (weight 7 branch3), (weight 6 branch0), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
  · apply splitInteger p (37) <;> intro branch1
    · apply splitInteger vertices (47) <;> intro branch2
      · cutSum (weight 4 branch2), (weight 8 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 4 branch2), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · apply splitInteger vertices (48) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch1), (weight 4 hphys), surplus
          · apply splitInteger c (1) <;> intro branch5
            · cutSum (weight 4 branch5), (weight 4 branch4), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
            · cutSum (weight 12 branch5), (weight 5 branch1), (weight 2 hc1), (weight 6 hspill), (weight 6 hreserve0), (weight 3 hreserve1), (weight 6 hcap), (weight 2 hf4), (weight 2 hf9), (weight 4 hm9), (weight 2 hqov), (weight 2 hcb), (weight 4 surplus)
    · cutSum (weight 15 branch1), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

theorem case11110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case11111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 6 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 3 branch3), (weight 10 branch2), (weight 8 branch1), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hv4), (weight 2 hvc9), (weight 2 hcd), surplus
        · cutSum (weight 7 branch3), (weight 6 branch0), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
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

end Matmul4x4.Proofs.FiveFamilyCounts
