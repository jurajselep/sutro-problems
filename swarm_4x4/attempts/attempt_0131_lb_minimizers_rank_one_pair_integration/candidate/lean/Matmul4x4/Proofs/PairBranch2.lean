import Matmul4x4.Proofs.TwoFinalCuts

set_option linter.unusedVariables false
namespace Matmul4x4.Proofs.PairIntegration.Numeric

theorem branch_2000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+4*p+2*r9-590) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpbad))))
  omega

theorem branch_2001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqb : 0 ≤ q4-2) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_2002 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_2003 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hcopy9 : 0 ≤ c+2*n0+2*t0+4*p+4*r9-760) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+4*p+2*r9-590) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) he) hcopy9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hfour) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hch9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))))
  omega

theorem branch_2004 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_2005 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hinc : 0 ≤ -5*c+8*p+4*dd-480) (hfour : 0 ≤ n1+m4+d-dd+4) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+4*p+2*r9-590) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) (hpexact : 0 ≤ -p+36) : False := by
  by_cases h : c ≤ 1
  · have b0 : 0 ≤ -c+1 := by omega
    by_cases h : c ≤ 0
    · have b1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpbad) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) b1)))))
      omega
    · have b1 : 0 ≤ c-1 := by omega
      by_cases h : dd ≤ 49
      · have b2 : 0 ≤ -dd+49 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) b1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) b2)))
        omega
      · have b2 : 0 ≤ dd-50 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpbad) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) b0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) b2)))))
        omega
  · have b0 : 0 ≤ c-2 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpexact) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) b0))))
    omega

theorem branch_2010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_2011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqb : 0 ≤ q4-2) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_2012 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_2013 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (zc : 0 ≤ c) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg zc (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)) (Int.add_nonneg hch9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hdbad) hpexact))))
  omega

theorem branch_2014 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_2015 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (zc : 0 ≤ c) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg zc (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)) (Int.add_nonneg hch9 (Int.add_nonneg hpbad (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hdbad)))))
  omega

theorem branch_2100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqb : 0 ≤ q4-2) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) hdual))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpair9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) zc))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hpbad)))))
  omega

theorem branch_2101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqb : 0 ≤ q4-2) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_2102 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_2103 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqb : 0 ≤ q4-2) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hnine) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcomb9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hch)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hpexact)))))
  omega

theorem branch_2104 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_2105 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqb : 0 ≤ q4-2) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hnine) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcomb9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hch)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hdbad)))))
  omega

theorem branch_2110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (zc : 0 ≤ c) (hqb : 0 ≤ q4-2) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ -p+34) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hch9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpbad))))
  omega

theorem branch_2111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316) (hgl : 0 ≤ -c+4*g) (hqb : 0 ≤ q4-2) (hpbad : 0 ≤ p-37) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hhall9r)) (Int.add_nonneg hgl (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpbad)))))
  omega

theorem branch_2112 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hpbad : 0 ≤ -p+35) (hdbad : 0 ≤ -dd+49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad)))
  omega

theorem branch_2113 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqb : 0 ≤ q4-2) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hdbad : 0 ≤ dd-51) (hpexact : 0 ≤ p-35) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hnine) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg hch (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hpexact)))))
  omega

theorem branch_2114 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480) (zc : 0 ≤ c) (hdbad : 0 ≤ -dd+47) (hpexact : 0 ≤ -p+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg hinc (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hdbad) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpexact)))
  omega

theorem branch_2115 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382) (hfour : 0 ≤ n1+m4+d-dd+4) (hnine : 0 ≤ c+n1+r9+d-dd-22) (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10) (hqb : 0 ≤ q4-2) (hch : 0 ≤ -5*c+2*n0+2*m4+8*p-408) (hch9 : 0 ≤ -3*c+2*t0+2*p+2*r9-524) (hpbad : 0 ≤ p-36) (hdbad : 0 ≤ dd-49) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hfour)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hnine) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcomb9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg hch (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hch9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hpbad) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hdbad)))))
  omega

end Matmul4x4.Proofs.PairIntegration.Numeric
