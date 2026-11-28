import Matmul4x4.Proofs.TwoFinalCuts

set_option linter.unusedVariables false
namespace Matmul4x4.Proofs.PairIntegration.Numeric

theorem branch_3000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+4*p+2*r9-590) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpbad))))
  omega

theorem branch_3001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqa : 0 ≤ q4-3) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_3002 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_3003 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hcopy9 : 0 ≤ c+2*n0+2*t0+4*p+4*r9-760) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch : 0 ≤ -5*c+2*m4+2*t0+4*p-538) (hdbad : 0 ≤ dd-51) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he) hcopy9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hfour) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hnine) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) hch) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hdbad)))))
  omega

theorem branch_3004 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_3005 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqa : 0 ≤ q4-3) (hpbad : 0 ≤ p-36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_3010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_3011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqa : 0 ≤ q4-3) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_3012 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_3013 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hdbad : 0 ≤ dd-51) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hfour) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hdbad)))))
  omega

theorem branch_3014 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_3015 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg zc (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)) (Int.add_nonneg hch9 (Int.add_nonneg hpbad (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hdbad)))))
  omega

theorem branch_3100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) hdual))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpair9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) zc))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hpbad)))))
  omega

theorem branch_3101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqa : 0 ≤ q4-3) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_3102 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ -p+35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) hdual))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpair9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) zc))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hpbad)))))
  omega

theorem branch_3103 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zc))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hpexact)))))
  omega

theorem branch_3104 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_3105 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqa : 0 ≤ q4-3) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hnine) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcomb9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hch)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hdbad)))))
  omega

theorem branch_3110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_3111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqa : 0 ≤ q4-3) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_3112 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_3113 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (zc : 0 ≤ c) (hqa : 0 ≤ q4-3) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hdbad : 0 ≤ dd-51) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hfour) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hdbad)))))
  omega

theorem branch_3114 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_3115 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqa : 0 ≤ q4-3) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hnine) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqa))) (Int.add_nonneg (Int.add_nonneg hch (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hdbad)))))
  omega

end Matmul4x4.Proofs.PairIntegration.Numeric
