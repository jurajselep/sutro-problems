import Matmul4x4.Proofs.TwoFinalCuts

set_option linter.unusedVariables false
namespace Matmul4x4.Proofs.PairIntegration.Numeric

theorem branch_1000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hch9 : 0 ≤ -3*c+2*t0+4*p+2*r9-590) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpbad))))
  omega

theorem branch_1001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hinc : 0 ≤ -5*c+8*p+4*dd-480) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hqfinal : 0 ≤ n4+m4-42) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hinc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcomb9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r) hgl)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hpbad)))))
  omega

theorem branch_1002 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_1003 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-42) (hch9 : 0 ≤ -3*c+2*t0+4*p+2*r9-590) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  by_cases h : c ≤ 0
  · have b0 : 0 ≤ -c := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hpexact) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) b0)))))
    omega
  · have b0 : 0 ≤ c-1 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) b0))))
    omega

theorem branch_1004 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_1005 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hinc : 0 ≤ -5*c+8*p+4*dd-480) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-42) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hinc) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcomb9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))))
  omega

theorem branch_1010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_1011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hqfinal : 0 ≤ n4+m4-42) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) zd))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hpbad)))))
  omega

theorem branch_1012 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_1013 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (zc : 0 ≤ c) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hfour) zc) (Int.add_nonneg hch9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hdbad) hpexact))))
  omega

theorem branch_1014 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_1015 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-42) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hpaired))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) hdbad)))))
  omega

theorem branch_1100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) hdual))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hpbad)))))
  omega

theorem branch_1101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hinc : 0 ≤ -5*c+8*p+4*dd-480) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hqfinal : 0 ≤ n4+m4-42) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hinc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcomb9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r) hgl)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hpbad)))))
  omega

theorem branch_1102 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_1103 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hnine) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcomb9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hch) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hpexact)))))
  omega

theorem branch_1104 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_1105 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-42) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hdual)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hpair9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcomb9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hch)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) hdbad)))))
  omega

theorem branch_1110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_1111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hqfinal : 0 ≤ n4+m4-42) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) zd))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hpbad)))))
  omega

theorem branch_1112 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_1113 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hnine) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9) hch)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hpexact)))))
  omega

theorem branch_1114 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_1115 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-42) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hpaired))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 39 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) hdbad)))))
  omega

end Matmul4x4.Proofs.PairIntegration.Numeric
