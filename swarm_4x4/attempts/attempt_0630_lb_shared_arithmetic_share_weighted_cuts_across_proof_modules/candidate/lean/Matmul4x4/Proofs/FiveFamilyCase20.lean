import Matmul4x4.Proofs.IntegerCutGroup2
import Matmul4x4.Proofs.IntegerCutGroup5
import Matmul4x4.Proofs.IntegerCuts
import Matmul4x4.Proofs.FiveFamilyTypes
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
open Matmul4x4.Proofs.IntegerCuts
theorem case20000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  exact cut50 outside hgl hI hreserve0 hcap hreserve1 hl9 hc1 zd he hqfinal hp0 hqb

theorem case20001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  exact cut59 surplus hreserve0 hcap hreserve1 hl9 hqov hc1 zd he hf4 hqfinal hp0 hqb

theorem case20010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  exact cut50 outside hgl hI hreserve0 hcap hreserve1 hl9 hc1 zd he hqfinal hp0 hqb

theorem case20011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  exact cut59 surplus hreserve0 hcap hreserve1 hl9 hqov hc1 zd he hf4 hqfinal hp0 hqb

theorem case20100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  exact cut50 outside hgl hI hreserve0 hcap hreserve1 hl9 hc1 zd he hqfinal hp0 hqb

theorem case20101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  exact cut59 surplus hreserve0 hcap hreserve1 hl9 hqov hc1 zd he hf4 hqfinal hp0 hqb

theorem case20110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  exact cut50 outside hgl hI hreserve0 hcap hreserve1 hl9 hc1 zd he hqfinal hp0 hqb

theorem case20111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  exact cut59 surplus hreserve0 hcap hreserve1 hl9 hqov hc1 zd he hf4 hqfinal hp0 hqb

end Matmul4x4.Proofs.FiveFamilyCounts
