import Matmul4x4.Proofs.TwoFinalCuts

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
namespace Matmul4x4.Proofs.SurplusCounts

private theorem case00000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case00001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case00010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case00011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case00100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case00101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case00110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case00111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case01000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case01001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : dd ≤ 121
  · have branch0 : 0 ≤ -dd+121 := by omega
    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
    omega
  · have branch0 : 0 ≤ dd-122 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) surplus)))))
    omega

private theorem case01010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case01011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
  omega

private theorem case01100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case01101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
  omega

private theorem case01110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case01111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) zc) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
  omega

private theorem case10000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case10001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case10010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case10011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case10100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case10101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case10110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case10111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
  omega

private theorem case11000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case11001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-42) (hca : 0 ≤ m4+t0+2*p-2*dd-29) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 35
  · have branch0 : 0 ≤ -p+35 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hca) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega
  · have branch0 : 0 ≤ p-36 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : dd ≤ 122
        · have branch3 : 0 ≤ -dd+122 := by omega
          have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) surplus))
          omega
        · have branch3 : 0 ≤ dd-123 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
          omega

private theorem case11010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case11011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega
  · have branch0 : 0 ≤ p-37 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
    omega

private theorem case11100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case11101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hf9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega
  · have branch0 : 0 ≤ p-37 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
    omega

private theorem case11110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case11111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
      omega
  · have branch0 : 0 ≤ p-37 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) surplus)))))
    omega

private theorem case20000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case20001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
  omega

private theorem case20010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case20011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
  omega

private theorem case20100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case20101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
  omega

private theorem case20110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) outside)))))
  omega

private theorem case20111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zd : 0 ≤ d) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hqb))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) hp0) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) surplus)))))
  omega

private theorem case21000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case21001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : p ≤ 35
  · have branch0 : 0 ≤ -p+35 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) surplus)))))
    omega
  · have branch0 : 0 ≤ p-36 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
          omega
        · have branch3 : 0 ≤ c-1 := by omega
          by_cases split : dd ≤ 122
          · have branch4 : 0 ≤ -dd+122 := by omega
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) surplus))
            omega
          · have branch4 : 0 ≤ dd-123 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) surplus)))))
            omega
      · have branch2 : 0 ≤ p-37 := by omega
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega
          by_cases split : c ≤ 0
          · have branch4 : 0 ≤ -c := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
            omega
          · have branch4 : 0 ≤ c-1 := by omega
            by_cases split : dd ≤ 122
            · have branch5 : 0 ≤ -dd+122 := by omega
              have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch4) surplus))
              omega
            · have branch5 : 0 ≤ dd-123 := by omega
              have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch5) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg branch2 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) (Int.add_nonneg hl4 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
              omega
        · have branch3 : 0 ≤ c-2 := by omega
          by_cases split : dd ≤ 123
          · have branch4 : 0 ≤ -dd+123 := by omega
            have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) surplus))
            omega
          · have branch4 : 0 ≤ dd-124 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) surplus)))))
            omega

private theorem case21010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case21011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : dd ≤ 121
  · have branch0 : 0 ≤ -dd+121 := by omega
    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
    omega
  · have branch0 : 0 ≤ dd-122 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) surplus)))))
    omega

private theorem case21100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case21101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : dd ≤ 121
  · have branch0 : 0 ≤ -dd+121 := by omega
    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
    omega
  · have branch0 : 0 ≤ dd-122 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 35 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) surplus)))))
    omega

private theorem case21110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) outside)))))
  omega

private theorem case21111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  by_cases split : dd ≤ 121
  · have branch0 : 0 ≤ -dd+121 := by omega
    have neg := (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) zc) surplus))
    omega
  · have branch0 : 0 ≤ dd-122 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) hl9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) surplus)))))
    omega

private theorem case30000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : c ≤ 2
  · have branch0 : 0 ≤ -c+2 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hp0)))))
    omega
  · have branch0 : 0 ≤ c-3 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega

private theorem case30001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega

private theorem case30010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : c ≤ 2
  · have branch0 : 0 ≤ -c+2 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hp0)))))
    omega
  · have branch0 : 0 ≤ c-3 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega

private theorem case30011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega

private theorem case30100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : c ≤ 2
  · have branch0 : 0 ≤ -c+2 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hp0)))))
    omega
  · have branch0 : 0 ≤ c-3 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega

private theorem case30101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega

private theorem case30110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : c ≤ 2
  · have branch0 : 0 ≤ -c+2 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hp0)))))
    omega
  · have branch0 : 0 ≤ c-3 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega

private theorem case30111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf9) hl4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.add_nonneg hp0 surplus))))
  omega

private theorem case31000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : p ≤ 38
  · have branch0 : 0 ≤ -p+38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 67 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega
  · have branch0 : 0 ≤ p-39 := by omega
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega
      by_cases split : p ≤ 39
      · have branch2 : 0 ≤ -p+39 := by omega
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
          omega
        · have branch3 : 0 ≤ c-1 := by omega
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega
          · have branch4 : 0 ≤ dd-122 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
            omega
      · have branch2 : 0 ≤ p-40 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
        omega
    · have branch1 : 0 ≤ c-2 := by omega
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega
        · have branch3 : 0 ≤ p-40 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega
      · have branch2 : 0 ≤ c-3 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
        omega

private theorem case31001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) surplus)))))
  omega

private theorem case31010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : p ≤ 38
  · have branch0 : 0 ≤ -p+38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 67 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega
  · have branch0 : 0 ≤ p-39 := by omega
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega
        · have branch3 : 0 ≤ dd-122 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
          omega
    · have branch1 : 0 ≤ c-2 := by omega
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega
        · have branch3 : 0 ≤ p-40 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega
      · have branch2 : 0 ≤ c-3 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
        omega

private theorem case31011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
  omega

private theorem case31100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : p ≤ 38
  · have branch0 : 0 ≤ -p+38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 67 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega
  · have branch0 : 0 ≤ p-39 := by omega
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega
        · have branch3 : 0 ≤ dd-122 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
          omega
    · have branch1 : 0 ≤ c-2 := by omega
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega
        · have branch3 : 0 ≤ p-40 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega
      · have branch2 : 0 ≤ c-3 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
        omega

private theorem case31101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcb) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
  omega

private theorem case31110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hr9 : 0 ≤ r9-34) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (outside : 0 ≤ -3*c+4*p-g-152) : False := by
  by_cases split : p ≤ 38
  · have branch0 : 0 ≤ -p+38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 67 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
    omega
  · have branch0 : 0 ≤ p-39 := by omega
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega
        · have branch3 : 0 ≤ dd-122 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqa)))))
          omega
    · have branch1 : 0 ≤ c-2 := by omega
      by_cases split : c ≤ 2
      · have branch2 : 0 ≤ -c+2 := by omega
        by_cases split : p ≤ 39
        · have branch3 : 0 ≤ -p+39 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) outside)))
          omega
        · have branch3 : 0 ≤ p-40 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch3) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hr9) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) hgl)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa)))))
          omega
      · have branch2 : 0 ≤ c-3 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 25 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hr9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) zd))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hl4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) outside)))))
        omega

private theorem case31111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385) (zc : 0 ≤ c) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hqa : 0 ≤ q4-3) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) (surplus : 0 ≤ -5*c+4*dd-485) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) zc)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcd) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) surplus)))))
  omega
private theorem refute (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31)
    (hc4 : 0 ≤ c+n4-28)
    (he : 0 ≤ e4-12)
    (hspill : 0 ≤ q4+e4-13)
    (hr9 : 0 ≤ r9-34)
    (hreserve0 : 0 ≤ -n0+t0-3*p-d-32)
    (hreserve1 : 0 ≤ -p+2*q1-2*d-32)
    (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+385)
    (hgl : 0 ≤ -c+4*g)
    (zc : 0 ≤ c)
    (zd : 0 ≤ d)
    (hI : 0 ≤ -c+dd-g-120)
    (hf4 : 0 ≤ n1+m4+2*p+d-dd+4)
    (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22)
    (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10)
    (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24)
    (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76)
    (alt0 : (0 ≤ -q4 ∧ 0 ≤ q4 ∧ 0 ≤ 3*n4+m4-96 ∧ 0 ≤ n4+m4-43) ∨ (0 ≤ -q4+1 ∧ 0 ≤ q4-1 ∧ 0 ≤ 3*n4+m4-95 ∧ 0 ≤ n4+m4-42) ∨ (0 ≤ -q4+2 ∧ 0 ≤ q4-2 ∧ 0 ≤ 3*n4+m4-92 ∧ 0 ≤ n4+m4-39) ∨ (0 ≤ q4-3))
    (alt1 : (0 ≤ p-40) ∨ (0 ≤ dd-121))
    (alt2 : (0 ≤ m4+t0+2*p-2*dd-29) ∨ (0 ≤ n0+m4+4*p-2*dd+36))
    (alt3 : (0 ≤ c+t0+2*p+r9-2*dd-55) ∨ (0 ≤ c+n0+4*p+r9-2*dd+10))
    (alt4 : (0 ≤ -3*c+4*p-g-152) ∨ (0 ≤ -5*c+4*dd-485))
    : False := by
  rcases alt0 with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa
  all_goals rcases alt1 with hp0 | hp1
  all_goals rcases alt2 with hca | hcb
  all_goals rcases alt3 with hcc | hcd
  all_goals rcases alt4 with outside | surplus
  · exact case00000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case00010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case00100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case00110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case00111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case01000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case01001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc hf4 hm9 hqfinal hcc surplus
  · exact case01010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case01011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc hf4 hm9 hqfinal hcd surplus
  · exact case01100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case01101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hqfinal hcb surplus
  · exact case01110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case01111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc hf4 hm9 hqfinal hcd surplus
  · exact case10000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case10010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case10100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case10110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp0 outside
  · exact case10111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap zd hm9 hl9 hqfinal hp0 surplus
  · exact case11000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case11001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc hf9 hm9 hqfinal hca surplus
  · exact case11010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case11011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc zd hf4 hm9 hl9 hqfinal hcd surplus
  · exact case11100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case11101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc zd hf4 hf9 hm9 hl9 hqfinal hcb surplus
  · exact case11110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hgl zd hI hl9 hqfinal hp1 outside
  · exact case11111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap zc zd hf4 hm9 hl9 hqfinal hcd surplus
  · exact case20000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case20010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case20100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case20110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp0 outside
  · exact case20111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap zd hf4 hl9 hqb hqov hqfinal hp0 surplus
  · exact case21000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp1 outside
  · exact case21001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hl9 hqb hqov hcc surplus
  · exact case21010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp1 outside
  · exact case21011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hm9 hl9 hqb hcd surplus
  · exact case21100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp1 outside
  · exact case21101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl9 hqb hcb surplus
  · exact case21110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqfinal hp1 outside
  · exact case21111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hm9 hl9 hqb hcd surplus
  · exact case30000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hl4 hqa hp0 outside
  · exact case30001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hf9 hl4 hqa hp0 surplus
  · exact case30010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hl4 hqa hp0 outside
  · exact case30011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hf9 hl4 hqa hp0 surplus
  · exact case30100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hl4 hqa hp0 outside
  · exact case30101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hf9 hl4 hqa hp0 surplus
  · exact case30110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hl4 hqa hp0 outside
  · exact case30111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hf9 hl4 hqa hp0 surplus
  · exact case31000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hf4 hf9 hl4 hl9 hqa hp1 outside
  · exact case31001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hl4 hqa hcc surplus
  · exact case31010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hf4 hf9 hl4 hl9 hqa hp1 outside
  · exact case31011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hqa hcd surplus
  · exact case31100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hf4 hf9 hl4 hl9 hqa hp1 outside
  · exact case31101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hqa hcb surplus
  · exact case31110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl zd hI hf4 hf9 hl4 hl9 hqa hp1 outside
  · exact case31111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap zc hf4 hf9 hm9 hl4 hqa hcd surplus

theorem counts (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G : Nat)
    (hc1 : 31 ≤ c + n₁)
    (hc4 : 28 ≤ c + n₄)
    (he : 12 ≤ e₄)
    (hspill : 13 ≤ q₄ + e₄)
    (hr9 : 34 ≤ r₉)
    (hreserve0 : n₀ + 3*prod + d + 32 ≤ t₀)
    (hreserve1 : prod + 2*d + 32 ≤ 2*q₁)
    (hcap : n₁ + n₄ + m₄ + q₄ + t₀ + prod + q₁ + e₄ + r₉ ≤ 385)
    (hgl : c ≤ 4*G)
    (hI : c + G + 120 ≤ H)
    (hf4 : H ≤ n₁ + m₄ + 2*prod + d + 4)
    (hf9 : H + 22 ≤ c + n₁ + 2*prod + r₉ + d)
    (hm9 : 2*H ≤ c + n₀ + 4*prod + r₉ + 2*d + 10)
    (hl4 : 2*H + 24 ≤ c + 2*n₀ + 2*m₄ + 4*prod + 2*d)
    (hl9 : 2*H + 76 ≤ 3*c + 2*n₀ + 4*prod + 2*r₉ + 2*d)
    (overlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (finals : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)
    (alt1 : (40 ≤ prod) ∨ (121 ≤ H))
    (alt2 : (2*H + 29 ≤ m₄ + t₀ + 2*prod) ∨ (2*H ≤ n₀ + m₄ + 4*prod + 36))
    (alt3 : (2*H + 55 ≤ c + t₀ + 2*prod + r₉) ∨ (2*H ≤ c + n₀ + 4*prod + r₉ + 10))
    (alt4 : (3*c + G + 152 ≤ 4*prod) ∨ (5*c + 485 ≤ 4*H))
    : False := by
  apply refute (c : Int) (n₀ : Int) (n₁ : Int) (n₄ : Int) (m₄ : Int) (q₄ : Int) (t₀ : Int) (prod : Int) (q₁ : Int) (e₄ : Int) (r₉ : Int) (d : Int) (H : Int) (G : Int)
  · clear hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hm9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hl4 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl9 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 overlap finals alt1 alt2 alt3 alt4
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 alt1 alt2 alt3 alt4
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
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt2 alt3 alt4
    rcases alt1 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt3 alt4
    rcases alt2 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt4
    rcases alt3 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 he hspill hr9 hreserve0 hreserve1 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    rcases alt4 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)

end Matmul4x4.Proofs.SurplusCounts
