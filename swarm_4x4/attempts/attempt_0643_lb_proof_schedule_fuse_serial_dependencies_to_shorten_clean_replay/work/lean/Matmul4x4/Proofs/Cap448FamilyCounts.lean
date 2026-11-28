import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.Cap448FamilyTypes
import Matmul4x4.Proofs.TwoFinalCuts
import Matmul4x4.Proofs.Cap448FamilyCase21
import Matmul4x4.Proofs.Cap448FamilyCase31

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case20000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  apply splitInteger p (40) <;> intro branch0
  · apply splitInteger c (2) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 hp0)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case20001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 25 hp0), (weight 7 surplus)

theorem case20010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  apply splitInteger p (40) <;> intro branch0
  · apply splitInteger c (2) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 hp0)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case20011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 25 hp0), (weight 7 surplus)

theorem case20100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  apply splitInteger p (40) <;> intro branch0
  · apply splitInteger c (2) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 hp0)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case20101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 25 hp0), (weight 7 surplus)

theorem case20110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  apply splitInteger p (40) <;> intro branch0
  · apply splitInteger c (2) <;> intro branch1
    · cutSum (weight 5 branch1), (weight 4 hc1), (weight 4 he), (weight 4 hreserve0), (weight 2 hreserve1), (weight 4 hcap), hgl, (weight 4 zd), (weight 4 hI), (weight 2 hl9), (weight 4 hqb), (weight 4 hqfinal), (weight 10 hp0)
    · cutSum (weight 13 branch1), (weight 16 branch0), hgl, (weight 4 outside)
  · cutSum (weight 25 branch0), (weight 26 hc1), (weight 26 he), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqb), (weight 26 hqfinal), (weight 10 outside)

theorem case20111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 8 hc1), (weight 18 he), (weight 18 hreserve0), (weight 9 hreserve1), (weight 18 hcap), (weight 8 zd), (weight 10 hf4), (weight 9 hl9), (weight 18 hqb), (weight 5 hqov), (weight 3 hqfinal), (weight 25 hp0), (weight 7 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case10000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case10001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

theorem case10010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case10011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

theorem case10100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case10101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

theorem case10110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case10111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case00000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case00001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

theorem case00010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case00011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

theorem case00100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case00101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

theorem case00110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  cutSum (weight 26 hc1), (weight 26 hspill), (weight 26 hreserve0), (weight 13 hreserve1), (weight 26 hcap), (weight 9 hgl), (weight 26 zd), (weight 26 hI), (weight 13 hl9), (weight 26 hqfinal), (weight 25 hp0), (weight 10 outside)

theorem case00111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  cutSum (weight 14 hc1), (weight 14 hspill), (weight 14 hreserve0), (weight 7 hreserve1), (weight 14 hcap), (weight 4 zd), (weight 10 hm9), (weight 2 hl9), (weight 14 hqfinal), (weight 15 hp0), (weight 6 surplus)

end Matmul4x4.Proofs.Cap448FamilyCounts
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
private theorem refute (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31)
    (hc4 : 0 ≤ c+n4-28)
    (hcut3 : 0 ≤ 3*n4+m4+3*q4-93)
    (he : 0 ≤ e4-12)
    (hspill : 0 ≤ q4+e4-13)
    (hr9 : 0 ≤ r9-34)
    (hreserve0 : 0 ≤ -n0+t0-3*p-d-32)
    (hreserve1 : 0 ≤ -p+2*q1-2*d-32)
    (hhall : 0 ≤ 2*n0+2*m4+4*p+2*d-264)
    (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316)
    (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387)
    (hgl : 0 ≤ -c+4*g)
    (hgu : 0 ≤ c-4*g+3)
    (zc : 0 ≤ c)
    (zd : 0 ≤ d)
    (hI : 0 ≤ -c+dd-g-120)
    (hf4 : 0 ≤ n1+m4+2*p+d-dd+4)
    (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22)
    (hm4 : 0 ≤ n0+m4+4*p+2*d-2*dd+36)
    (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10)
    (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24)
    (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76)
    (hcopyR4 : 0 ≤ c+n0+2*m4+t0+2*p-2*dd-88)
    (hcopyR9 : 0 ≤ 3*c+n0+t0+2*p+2*r9-2*dd-140)
    (hphys : 0 ≤ 2*p-dd+vertices)
    (hv4 : 0 ≤ n1+m4+d-vertices+4)
    (hv9 : 0 ≤ c+n1+r9+d-vertices-22)
    (hvc4 : 0 ≤ n0+m4+2*d-2*vertices+36)
    (hvc9 : 0 ≤ c+n0+r9+2*d-2*vertices+10)
    (alt0 : ((0 ≤ -q4) ∧ (0 ≤ q4) ∧ (0 ≤ 3*n4+m4-96) ∧ (0 ≤ n4+m4-43)) ∨ ((0 ≤ -q4+1) ∧ (0 ≤ q4-1) ∧ (0 ≤ 3*n4+m4-95) ∧ (0 ≤ n4+m4-42)) ∨ ((0 ≤ -q4+2) ∧ (0 ≤ q4-2) ∧ (0 ≤ 3*n4+m4-92) ∧ (0 ≤ n4+m4-39)) ∨ ((0 ≤ q4-3)))
    (alt1 : ((0 ≤ p-40)) ∨ ((0 ≤ dd-121)))
    (alt2 : ((0 ≤ m4+t0+2*p-2*dd-29)) ∨ ((0 ≤ n0+m4+4*p-2*dd+36)))
    (alt3 : ((0 ≤ c+t0+2*p+r9-2*dd-55)) ∨ ((0 ≤ c+n0+4*p+r9-2*dd+10)))
    (alt4 : ((0 ≤ -3*c+4*p-g-152) ∧ (0 ≤ p-39)) ∨ ((0 ≤ -5*c+4*dd-485)))
    (excluded : ¬FamilyInt p c vertices) : False := by
  rcases alt0 with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa
  all_goals rcases alt1 with hp0 | hp1
  all_goals rcases alt2 with hca | hcb
  all_goals rcases alt3 with hcc | hcd
  all_goals rcases alt4 with ⟨outside,large⟩ | surplus
  · exact case00000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case00010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case00100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case00110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case01000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case01001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap hgl zc zd hf4 hm9 hl9 hphys hv4 hv9 hvc9 hqov hqfinal hca hcc surplus excluded
  · exact case01010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case01011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap zc zd hf4 hm9 hl9 hphys hv4 hvc9 hqov hqfinal hcd surplus excluded
  · exact case01100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case01101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap zc zd hf4 hf9 hm9 hl9 hphys hv4 hv9 hvc9 hqov hqfinal hcb surplus excluded
  · exact case01110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case01111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap zc zd hf4 hm9 hl9 hphys hv4 hvc9 hqov hqfinal hcd surplus excluded
  · exact case10000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case10010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case10100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case10110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case11000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case11001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap hgl hgu zc zd hf4 hf9 hm4 hm9 hl4 hl9 hphys hv4 hv9 hvc4 hvc9 hqov hqfinal hca hcc surplus excluded
  · exact case11010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case11011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap hgl zc zd hf4 hm4 hm9 hl4 hl9 hphys hv4 hvc4 hvc9 hqov hqfinal hcd surplus excluded
  · exact case11100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case11101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap hgl hgu zc zd hf4 hf9 hm9 hl9 hphys hv4 hv9 hvc9 hqov hqfinal hcb surplus excluded
  · exact case11110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal outside large
  · exact case11111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hspill hreserve0 hreserve1 hcap hgl zc zd hf4 hm9 hl9 hphys hv4 hvc9 hqov hqfinal hcd surplus excluded
  · exact case20000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case20010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case20100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case20110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case21000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zd hI hl4 hl9 hphys hqb hqfinal hp1 outside large
  · exact case21001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl hgu zc zd hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 hqb hqov hqfinal hca hcc surplus excluded
  · exact case21010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zd hI hf9 hl4 hl9 hphys hv9 hqb hqfinal hp1 outside large
  · exact case21011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zc zd hf4 hf9 hm9 hl4 hl9 hphys hv4 hv9 hvc4 hvc9 hqb hqov hqfinal hcd surplus excluded
  · exact case21100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zd hI hf9 hl4 hl9 hphys hv9 hqb hqfinal hp1 outside large
  · exact case21101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zc zd hf4 hf9 hm9 hl4 hl9 hphys hv4 hv9 hvc9 hqb hqov hqfinal hcb surplus excluded
  · exact case21110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zd hI hl4 hl9 hphys hqb hqfinal hp1 outside large
  · exact case21111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 he hreserve0 hreserve1 hcap hgl zc zd hf4 hm9 hl4 hl9 hphys hv4 hv9 hvc9 hqb hqov hqfinal hcd surplus excluded
  · exact case30000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hhall hcap hgl zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp0 outside excluded
  · exact case30001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap hf4 hl9 hqa hp0 surplus
  · exact case30010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp0 outside excluded
  · exact case30011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap hf4 hl9 hqa hp0 surplus
  · exact case30100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp0 outside excluded
  · exact case30101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap hf4 hl9 hqa hp0 surplus
  · exact case30110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hhall hcap hgl zd hI hf4 hf9 hl4 hl9 hphys hv4 hv9 hqa hp0 outside excluded
  · exact case30111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap hf4 hl9 hqa hp0 surplus
  · exact case31000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hcap hgl zc zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp1 outside large excluded
  · exact case31001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hcap hgl zc hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 hqa hca hcc surplus excluded
  · exact case31010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hcap hgl zc zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp1 outside large excluded
  · exact case31011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hl9 hphys hv4 hv9 hvc9 hqa hcd surplus
  · exact case31100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hcap hgl zc zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp1 outside large excluded
  · exact case31101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hl9 hphys hv4 hv9 hvc9 hqa hcb surplus
  · exact case31110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hcap hgl zc zd hI hf4 hl4 hl9 hphys hv4 hv9 hqa hp1 outside large excluded
  · exact case31111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hl9 hphys hv4 hv9 hvc9 hqa hcd surplus

theorem classify (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices : Nat)
    (hc1 : 31 ≤ c + n₁)
    (hc4 : 28 ≤ c + n₄)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄)
    (hspill : 13 ≤ q₄ + e₄)
    (hr9 : 34 ≤ r₉)
    (hreserve0 : n₀ + 3*prod + d + 32 ≤ t₀)
    (hreserve1 : prod + 2*d + 32 ≤ 2*q₁)
    (hhall : 264 ≤ 2*n₀ + 2*m₄ + 4*prod + 2*d)
    (hhall9 : 316 ≤ 2*c + 2*n₀ + 4*prod + 2*r₉ + 2*d)
    (hcap : n₁ + n₄ + m₄ + q₄ + t₀ + prod + q₁ + e₄ + r₉ ≤ 387)
    (hgl : c ≤ 4*G)
    (hgu : 4*G ≤ c + 3)
    (hI : c + G + 120 ≤ H)
    (hf4 : H ≤ n₁ + m₄ + 2*prod + d + 4)
    (hf9 : H + 22 ≤ c + n₁ + 2*prod + r₉ + d)
    (hm4 : 2*H ≤ n₀ + m₄ + 4*prod + 2*d + 36)
    (hm9 : 2*H ≤ c + n₀ + 4*prod + r₉ + 2*d + 10)
    (hl4 : 2*H + 24 ≤ c + 2*n₀ + 2*m₄ + 4*prod + 2*d)
    (hl9 : 2*H + 76 ≤ 3*c + 2*n₀ + 4*prod + 2*r₉ + 2*d)
    (hcopyR4 : 2*H + 88 ≤ c + n₀ + 2*m₄ + t₀ + 2*prod)
    (hcopyR9 : 2*H + 140 ≤ 3*c + n₀ + t₀ + 2*prod + 2*r₉)
    (hphys : H ≤ 2*prod + vertices)
    (hv4 : vertices ≤ n₁ + m₄ + d + 4)
    (hv9 : vertices + 22 ≤ c + n₁ + r₉ + d)
    (hvc4 : 2*vertices ≤ n₀ + m₄ + 2*d + 36)
    (hvc9 : 2*vertices ≤ c + n₀ + r₉ + 2*d + 10)
    (overlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (finals : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)
    (alt1 : ((40 ≤ prod)) ∨ ((121 ≤ H)))
    (alt2 : ((2*H + 29 ≤ m₄ + t₀ + 2*prod)) ∨ ((2*H ≤ n₀ + m₄ + 4*prod + 36)))
    (alt3 : ((2*H + 55 ≤ c + t₀ + 2*prod + r₉)) ∨ ((2*H ≤ c + n₀ + 4*prod + r₉ + 10)))
    (alt4 : ((3*c + G + 152 ≤ 4*prod) ∧ (39 ≤ prod)) ∨ ((5*c + 485 ≤ 4*H)))
    : Family prod c vertices := by
  apply Classical.byContradiction
  intro hex
  apply refute (c : Int) (n₀ : Int) (n₁ : Int) (n₄ : Int) (m₄ : Int) (q₄ : Int) (t₀ : Int) (prod : Int) (q₁ : Int) (e₄ : Int) (r₉ : Int) (d : Int) (H : Int) (G : Int) (vertices : Int)
  · clear hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc9 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 overlap finals alt1 alt2 alt3 alt4 hex
    omega -splitDisjunctions
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 alt1 alt2 alt3 alt4 hex
    by_cases hq : q₄ ≤ 2
    · have hv := overlap hq
      have hf := finals hq
      have hc : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · apply Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt2 alt3 alt4 hex
    rcases alt1 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt3 alt4 hex
    rcases alt2 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt4 hex
    rcases alt3 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 hex
    rcases alt4 with h | h
    · exact Or.inl ⟨by omega -splitDisjunctions, by omega -splitDisjunctions⟩
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9 overlap finals alt1 alt2 alt3 alt4
    intro h
    apply hex
    rcases h with ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩ | ⟨hp,hc,hd⟩
    · apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩
    · apply Or.inr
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
      apply Or.inr
      apply Or.inr
      apply Or.inr
      exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩

end Matmul4x4.Proofs.Cap448FamilyCounts
end
