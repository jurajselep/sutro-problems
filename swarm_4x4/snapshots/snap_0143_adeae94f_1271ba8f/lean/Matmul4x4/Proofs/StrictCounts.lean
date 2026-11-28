import Matmul4x4.Proofs.TwoFinalCuts

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
namespace Matmul4x4.Proofs.StrictCounts

private theorem case0000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case0001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case0010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case0011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case0100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqov : 0 ≤ 3*n4+m4-96) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) : False := by
  by_cases split : p ≤ 35
  · have branch0 : 0 ≤ -p+35 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc1) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hp1) hcc))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 96 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 90 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc1))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcc)))))
        omega
  · have branch0 : 0 ≤ p-36 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hc1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hI))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
    omega

private theorem case0101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 68 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcd)))))
  omega

private theorem case0110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 120 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 176 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 120 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 120 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 104 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcb)))))
  omega

private theorem case0111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqfinal : 0 ≤ n4+m4-43) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 17 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 68 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 52 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hcd)))))
  omega

private theorem case1000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case1001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case1010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case1011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hreserve0))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 32 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 64 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 11 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 44 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 22 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 34 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hp0)))))
  omega

private theorem case1100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hqov : 0 ≤ 3*n4+m4-95) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) : False := by
  by_cases split : p ≤ 35
  · have branch0 : 0 ≤ -p+35 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hc1) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.add_nonneg hf4 (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 13 by decide) hp1) hcc))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcc)))))
        omega
  · have branch0 : 0 ≤ p-36 := by omega
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : dd ≤ 121
        · have branch3 : 0 ≤ -dd+121 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
          omega
        · have branch3 : 0 ≤ dd-122 := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch3) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hspill)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqfinal)))))
          omega
    · have branch1 : 0 ≤ c-2 := by omega
      by_cases split : dd ≤ 122
      · have branch2 : 0 ≤ -dd+122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-123 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 84 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 100 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 120 by decide) hspill))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 100 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 120 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 29 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 116 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 80 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 90 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcc)))))
        omega

private theorem case1101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hp1) hcd))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hpair9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcd)))))
        omega
  · have branch0 : 0 ≤ p-37 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hI))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal)))))
    omega

private theorem case1110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg hf4 hf9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hp1) hcb))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpair9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcb)))))
        omega
  · have branch0 : 0 ≤ p-37 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hI))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal)))))
    omega

private theorem case1111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (hspill : 0 ≤ q4+e4-13) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqfinal : 0 ≤ n4+m4-42) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hspill) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hm9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hp1) hcd))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hspill) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hpair9))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcd)))))
        omega
  · have branch0 : 0 ≤ p-37 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 15 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hspill))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hI))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hm9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) hqfinal)))))
    omega

private theorem case2000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) hp0)))))
  omega

private theorem case2001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) hp0)))))
  omega

private theorem case2010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) hp0)))))
  omega

private theorem case2011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal) (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) hp0)))))
  omega

private theorem case2100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hp1 : 0 ≤ dd-121) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) : False := by
  by_cases split : p ≤ 36
  · have branch0 : 0 ≤ -p+36 := by omega
    by_cases split : p ≤ 35
    · have branch1 : 0 ≤ -p+35 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) hreserve1))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hI) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc)))))
        omega
    · have branch1 : 0 ≤ p-36 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega
          · have branch4 : 0 ≤ dd-122 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg branch1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
            omega
        · have branch3 : 0 ≤ c-2 := by omega
          by_cases split : dd ≤ 122
          · have branch4 : 0 ≤ -dd+122 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega
          · have branch4 : 0 ≤ dd-123 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) branch0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hgl)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hI) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcc)))))
            omega
  · have branch0 : 0 ≤ p-37 := by omega
    by_cases split : c ≤ 2
    · have branch1 : 0 ≤ -c+2 := by omega
      by_cases split : c ≤ 0
      · have branch2 : 0 ≤ -c := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
        omega
      · have branch2 : 0 ≤ c-1 := by omega
        by_cases split : c ≤ 1
        · have branch3 : 0 ≤ -c+1 := by omega
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch2)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega
          · have branch4 : 0 ≤ dd-122 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg branch0 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0) (Int.add_nonneg hreserve1 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg hl9 (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb)))))
            omega
        · have branch3 : 0 ≤ c-2 := by omega
          by_cases split : dd ≤ 122
          · have branch4 : 0 ≤ -dd+122 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega
          · have branch4 : 0 ≤ dd-123 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hf4))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqov)))))
            omega
    · have branch1 : 0 ≤ c-3 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc1))) (Int.add_nonneg (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hdual hpair9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hI) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hl9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqov)))))
      omega

private theorem case2101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hf9) hm9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hp1) hcd))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcd)))))
        omega
  · have branch0 : 0 ≤ p-38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal)))))
    omega

private theorem case2110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega
    by_cases split : c ≤ 0
    · have branch1 : 0 ≤ -c := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 19 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hf4 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hf9) hm9)) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hl4) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hp1) hcb))))
      omega
    · have branch1 : 0 ≤ c-1 := by omega
      by_cases split : dd ≤ 121
      · have branch2 : 0 ≤ -dd+121 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch1)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
        omega
      · have branch2 : 0 ≤ dd-122 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hpair9))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcb)))))
        omega
  · have branch0 : 0 ≤ p-38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal)))))
    omega

private theorem case2111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31) (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (zd : 0 ≤ d) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hm9 : 0 ≤ c+n0+4*p+r9+2*d-2*dd+10) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqb : 0 ≤ q4-2) (hqov : 0 ≤ 3*n4+m4-92) (hqfinal : 0 ≤ n4+m4-39) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  by_cases split : p ≤ 37
  · have branch0 : 0 ≤ -p+37 := by omega
    by_cases split : c ≤ 1
    · have branch1 : 0 ≤ -c+1 := by omega
      by_cases split : p ≤ 36
      · have branch2 : 0 ≤ -p+36 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hpaired))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hdual) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) hpair9) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hm9) (Int.mul_nonneg (show (0:Int) ≤ 40 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcd)))))
        omega
      · have branch2 : 0 ≤ p-37 := by omega
        by_cases split : c ≤ 0
        · have branch3 : 0 ≤ -c := by omega
          have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3) branch2) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hl9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hp1)))))
          omega
        · have branch3 : 0 ≤ c-1 := by omega
          by_cases split : dd ≤ 121
          · have branch4 : 0 ≤ -dd+121 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch4) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch3)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
            omega
          · have branch4 : 0 ≤ dd-122 := by omega
            have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) branch4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) branch0))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg hreserve1 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4))) (Int.add_nonneg hm9 (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hqb) hcd))))
            omega
    · have branch1 : 0 ≤ c-2 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 14 by decide) branch1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) branch0) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hc4))) (Int.add_nonneg (Int.add_nonneg hpaired (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) he)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hreserve1)))) (Int.add_nonneg (Int.add_nonneg hdual (Int.add_nonneg hpair9 (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hcap))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hqb) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcd)))))
      omega
  · have branch0 : 0 ≤ p-38 := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 50 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) hc1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpaired))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hreserve0)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 8 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 9 by decide) hgl) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 16 by decide) zd) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 18 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 36 by decide) hqb)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hqov) (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hqfinal)))))
    omega

private theorem case3000 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp0)))))
  omega

private theorem case3001 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp0)))))
  omega

private theorem case3010 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp0)))))
  omega

private theorem case3011 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp0 : 0 ≤ p-40) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hc4) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) he) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hp0)))))
  omega

private theorem case3100 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hf4 : 0 ≤ n1+m4+2*p+d-dd+4) (hf9 : 0 ≤ c+n1+2*p+r9+d-dd-22) (hl4 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (hcc : 0 ≤ c+t0+2*p+r9-2*dd-55) : False := by
  by_cases split : c ≤ 0
  · have branch0 : 0 ≤ -c := by omega
    have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 29 by decide) branch0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc4) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hf4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hf9) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqa) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
    omega
  · have branch0 : 0 ≤ c-1 := by omega
    by_cases split : dd ≤ 121
    · have branch1 : 0 ≤ -dd+121 := by omega
      have neg := (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) branch1) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) branch0)) (Int.add_nonneg hgl (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hI)))
      omega
    · have branch1 : 0 ≤ dd-122 := by omega
      by_cases split : c ≤ 1
      · have branch2 : 0 ≤ -c+1 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 29 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) branch1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hreserve1) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hcap) (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hf4))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) hcc)))))
        omega
      · have branch2 : 0 ≤ c-2 := by omega
        have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) branch2) (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hc4)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hpaired) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) he) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve0)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 7 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 28 by decide) hI))) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hl9) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 24 by decide) hqa) (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) hcc)))))
        omega

private theorem case3101 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 35 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 104 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcd)))))
  omega

private theorem case3110 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (hcb : 0 ≤ n0+m4+4*p-2*dd+36) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 30 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 104 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcb)))))
  omega

private theorem case3111 (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc4 : 0 ≤ c+n4-28) (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528) (he : 0 ≤ e4-12) (hreserve0 : 0 ≤ -n0+t0-3*p-d-32) (hreserve1 : 0 ≤ -p+2*q1-2*d-32) (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816) (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568) (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383) (hgl : 0 ≤ -c+4*g) (hI : 0 ≤ -c+dd-g-120) (hl9 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (hqa : 0 ≤ q4-3) (hp1 : 0 ≤ dd-121) (hcd : 0 ≤ c+n0+4*p+r9-2*dd+10) : False := by
  have neg := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hc4) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 35 by decide) hpaired) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) he))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hreserve0) (Int.mul_nonneg (show (0:Int) ≤ 10 by decide) hreserve1)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hdual) (Int.mul_nonneg (show (0:Int) ≤ 5 by decide) hpair9)))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hcap) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 26 by decide) hgl) (Int.mul_nonneg (show (0:Int) ≤ 104 by decide) hI))) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 60 by decide) hl9) (Int.mul_nonneg (show (0:Int) ≤ 160 by decide) hqa)) (Int.add_nonneg (Int.mul_nonneg (show (0:Int) ≤ 56 by decide) hp1) (Int.mul_nonneg (show (0:Int) ≤ 20 by decide) hcd)))))
  omega
private theorem refute (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31)
    (hc4 : 0 ≤ c+n4-28)
    (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528)
    (he : 0 ≤ e4-12)
    (hspill : 0 ≤ q4+e4-13)
    (hreserve0 : 0 ≤ -n0+t0-3*p-d-32)
    (hreserve1 : 0 ≤ -p+2*q1-2*d-32)
    (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816)
    (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568)
    (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+383)
    (hgl : 0 ≤ -c+4*g)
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
    : False := by
  rcases alt0 with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa
  all_goals rcases alt1 with hp0 | hp1
  all_goals rcases alt2 with hca | hcb
  all_goals rcases alt3 with hcc | hcd
  · exact case0000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case0001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case0010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case0011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case0100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hm9 hqov hqfinal hp1 hcc
  · exact case0101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hm9 hqfinal hp1 hcd
  · exact case0110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hm9 hqfinal hp1 hcb
  · exact case0111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hm9 hqfinal hp1 hcd
  · exact case1000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case1001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case1010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case1011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hl9 hqov hqfinal hp0
  · exact case1100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hm9 hqov hqfinal hp1 hcc
  · exact case1101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hf4 hm9 hl9 hqfinal hp1 hcd
  · exact case1110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hf4 hf9 hm9 hl9 hqfinal hp1 hcb
  · exact case1111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hf4 hm9 hl9 hqfinal hp1 hcd
  · exact case2000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hpaired he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqov hqfinal hp0
  · exact case2001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hpaired he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqov hqfinal hp0
  · exact case2010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hpaired he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqov hqfinal hp0
  · exact case2011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hpaired he hreserve0 hreserve1 hcap hgl zd hI hl9 hqb hqov hqfinal hp0
  · exact case2100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hm9 hl9 hqb hqov hp1 hcc
  · exact case2101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hf4 hf9 hm9 hl4 hl9 hqb hqov hqfinal hp1 hcd
  · exact case2110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hf4 hf9 hm9 hl4 hl9 hqb hqov hqfinal hp1 hcb
  · exact case2111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl zd hI hf4 hm9 hl9 hqb hqov hqfinal hp1 hcd
  · exact case3000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hgl hI hl9 hqa hp0
  · exact case3001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hgl hI hl9 hqa hp0
  · exact case3010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hgl hI hl9 hqa hp0
  · exact case3011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hgl hI hl9 hqa hp0
  · exact case3100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hcap hgl hI hf4 hf9 hl4 hl9 hqa hp1 hcc
  · exact case3101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl hI hl9 hqa hp1 hcd
  · exact case3110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl hI hl9 hqa hp1 hcb
  · exact case3111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl hI hl9 hqa hp1 hcd

theorem counts (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G : Nat)
    (hc1 : 31 ≤ c + n₁)
    (hc4 : 28 ≤ c + n₄)
    (hpaired : 5*c + 528 ≤ 4*n₁ + 4*m₄ + 6*prod + 4*q₁)
    (he : 12 ≤ e₄)
    (hspill : 13 ≤ q₄ + e₄)
    (hreserve0 : n₀ + 3*prod + d + 32 ≤ t₀)
    (hreserve1 : prod + 2*d + 32 ≤ 2*q₁)
    (hdual : 10*c + 816 ≤ 4*n₀ + 4*m₄ + 16*prod + 8*d)
    (hpair9 : c + 568 ≤ 4*n₁ + 8*prod + 4*r₉ + 4*d)
    (hcap : n₁ + n₄ + m₄ + q₄ + t₀ + prod + q₁ + e₄ + r₉ ≤ 383)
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
    : False := by
  apply refute (c : Int) (n₀ : Int) (n₁ : Int) (n₄ : Int) (m₄ : Int) (q₄ : Int) (t₀ : Int) (prod : Int) (q₁ : Int) (e₄ : Int) (r₉ : Int) (d : Int) (H : Int) (G : Int)
  · clear hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf9 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hm9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hl4 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl9 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 overlap finals alt1 alt2 alt3
    omega -splitDisjunctions
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 alt1 alt2 alt3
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
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt2 alt3
    rcases alt1 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt3
    rcases alt2 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc1 hc4 hpaired he hspill hreserve0 hreserve1 hdual hpair9 hcap hgl hI hf4 hf9 hm9 hl4 hl9 overlap finals alt1 alt2
    rcases alt3 with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)

end Matmul4x4.Proofs.StrictCounts
