import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case01000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hv4 : 0 ≤ n1+m4+d-vertices+4) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqfinal : 0 ≤ n4+m4-43) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (35) <;> intro branch0
  · apply splitInteger vertices (51) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (34) <;> intro branch2
      · cutSum (weight 10 branch2), (weight 4 hc4), (weight 4 hspill), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 4 hcc), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 9 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · apply splitInteger vertices (52) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch0), (weight 4 hphys), surplus
          · cutSum (weight 22 branch4), (weight 5 branch3), (weight 2 hc1), (weight 18 hc4), (weight 20 hspill), (weight 2 hreserve0), (weight 10 hreserve1), (weight 20 hcap), (weight 18 hv4), (weight 2 hvc9), (weight 2 hqfinal), (weight 18 hcc), (weight 9 surplus)
  · apply splitInteger vertices (49) <;> intro branch1
    · apply splitInteger p (36) <;> intro branch2
      · cutSum (weight 8 branch2), (weight 4 branch1), (weight 5 zc), (weight 4 hphys), surplus
      · cutSum (weight 15 branch2), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)
    · apply splitInteger p (36) <;> intro branch2
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 4 branch1), (weight 9 branch0), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · apply splitInteger vertices (50) <;> intro branch4
          · cutSum (weight 4 branch4), (weight 5 branch3), (weight 8 branch2), (weight 4 hphys), surplus
          · cutSum (weight 4 branch4), (weight 13 branch0), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 8 hm9), (weight 2 hvc9), (weight 10 hqfinal), (weight 4 surplus)
      · cutSum (weight 13 branch2), (weight 4 branch1), (weight 10 hc1), (weight 10 hspill), (weight 10 hreserve0), (weight 5 hreserve1), (weight 10 hcap), (weight 8 hm9), (weight 2 hvc9), (weight 10 hqfinal), (weight 4 surplus)

theorem case01010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 6 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 9 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · cutSum (weight 7 branch3), (weight 6 branch0), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
  · cutSum (weight 15 branch0), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

theorem case01100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqfinal : 0 ≤ n4+m4-43) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 6 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 9 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · cutSum (weight 7 branch3), (weight 6 branch0), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 2 hf4), (weight 2 hf9), (weight 2 hm9), (weight 2 hcb), (weight 3 surplus)
  · cutSum (weight 15 branch0), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

theorem case01110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (outside : 0 ≤ -3*c+4*p-g-152) (large : 0 ≤ p-39) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 10 outside), (weight 25 large)

theorem case01111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hphys : 0 ≤ 2*p-dd+vertices) (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  apply splitInteger p (36) <;> intro branch0
  · apply splitInteger vertices (49) <;> intro branch1
    · cutSum (weight 4 branch1), (weight 8 branch0), (weight 5 zc), (weight 4 hphys), surplus
    · apply splitInteger p (35) <;> intro branch2
      · cutSum (weight 6 branch2), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 7 zc), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
      · apply splitInteger c (0) <;> intro branch3
        · cutSum (weight 4 branch3), (weight 9 branch2), (weight 4 branch1), (weight 2 hc1), (weight 2 hspill), (weight 2 hreserve0), hreserve1, (weight 2 hcap), (weight 2 hvc9), (weight 2 hqfinal)
        · cutSum (weight 7 branch3), (weight 6 branch0), (weight 4 hc4), (weight 4 hspill), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), (weight 4 hf4), (weight 2 hm9), (weight 2 hcd), (weight 3 surplus)
  · cutSum (weight 15 branch0), (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 6 surplus)

end Matmul4x4.Proofs.FiveFamilyCounts
