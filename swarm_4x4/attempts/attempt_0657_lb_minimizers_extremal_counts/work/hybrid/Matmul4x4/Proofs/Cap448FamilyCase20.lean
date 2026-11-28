import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.Cap448FamilyTypes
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
