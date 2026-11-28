import Matmul4x4.Proofs.IntegerCuts
namespace Matmul4x4.Proofs.IntegerCuts
theorem cut4 {c g p : Int}
    (h0 : 0 ≤ -3*c+4*p-g-152) (h1 : 0 ≤ -c+4*g) (h2 : 0 ≤ -p+(40)) (h3 : 0 ≤ c-((2)+1)) : False := by
  cutSum (weight 4 h0), h1, (weight 16 h2), (weight 13 h3)

theorem cut10 {c dd p vertices : Int}
    (h0 : 0 ≤ -5*c+4*dd-485) (h1 : 0 ≤ -p+(37)) (h2 : 0 ≤ -vertices+(47)) (h3 : 0 ≤ 2*p-dd+vertices) (h4 : 0 ≤ c) : False := by
  cutSum h0, (weight 8 h1), (weight 4 h2), (weight 4 h3), (weight 5 h4)

theorem cut16 {c dd g p vertices : Int}
    (h0 : 0 ≤ -c+4*g) (h1 : 0 ≤ -c+dd-g-120) (h2 : 0 ≤ -p+(39)) (h3 : 0 ≤ -vertices+(43)) (h4 : 0 ≤ 2*p-dd+vertices) (h5 : 0 ≤ c-((0)+1)) : False := by
  cutSum h0, (weight 4 h1), (weight 8 h2), (weight 4 h3), (weight 4 h4), (weight 5 h5)

theorem cut22 {c d dd e4 g m4 n0 n1 n4 p q1 q4 r9 t0 : Int}
    (h0 : 0 ≤ -3*c+4*p-g-152) (h1 : 0 ≤ -c+4*g) (h2 : 0 ≤ -c+dd-g-120) (h3 : 0 ≤ -n0+t0-3*p-d-32) (h4 : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (h5 : 0 ≤ -p+2*q1-2*d-32) (h6 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (h7 : 0 ≤ c+n1-31) (h8 : 0 ≤ d) (h9 : 0 ≤ e4-12) (h10 : 0 ≤ n4+m4-39) (h11 : 0 ≤ p-((40)+1)) (h12 : 0 ≤ q4-2) : False := by
  cutSum (weight 10 h0), (weight 9 h1), (weight 26 h2), (weight 26 h3), (weight 26 h4), (weight 13 h5), (weight 13 h6), (weight 26 h7), (weight 26 h8), (weight 26 h9), (weight 26 h10), (weight 25 h11), (weight 26 h12)

theorem cut28 {c d dd e4 g m4 n0 n1 n4 p q1 q4 r9 t0 : Int}
    (h0 : 0 ≤ -c+(2)) (h1 : 0 ≤ -c+4*g) (h2 : 0 ≤ -c+dd-g-120) (h3 : 0 ≤ -n0+t0-3*p-d-32) (h4 : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (h5 : 0 ≤ -p+2*q1-2*d-32) (h6 : 0 ≤ c+2*n0+2*m4+4*p+2*d-2*dd-24) (h7 : 0 ≤ c+n1-31) (h8 : 0 ≤ c+n4-28) (h9 : 0 ≤ d) (h10 : 0 ≤ e4-12) (h11 : 0 ≤ p-((40)+1)) (h12 : 0 ≤ q4-3) (h13 : 0 ≤ r9-34) : False := by
  cutSum (weight 5 h0), h1, (weight 4 h2), (weight 4 h3), (weight 4 h4), (weight 2 h5), (weight 2 h6), (weight 4 h7), (weight 4 h8), (weight 4 h9), (weight 4 h10), (weight 10 h11), (weight 4 h12), (weight 4 h13)

theorem cut34 {c dd g p vertices : Int}
    (h0 : 0 ≤ -c+4*g) (h1 : 0 ≤ -c+dd-g-120) (h2 : 0 ≤ -p+(41)) (h3 : 0 ≤ -vertices+(41)) (h4 : 0 ≤ 2*p-dd+vertices) (h5 : 0 ≤ c-((2)+1)) : False := by
  cutSum h0, (weight 4 h1), (weight 8 h2), (weight 4 h3), (weight 4 h4), (weight 5 h5)

theorem cut40 {c d dd e4 m4 n0 n1 n4 p q1 q4 r9 t0 : Int}
    (h0 : 0 ≤ -c+(0)) (h1 : 0 ≤ -n0+t0-3*p-d-32) (h2 : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (h3 : 0 ≤ -p+2*q1-2*d-32) (h4 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (h5 : 0 ≤ c+n1-31) (h6 : 0 ≤ d) (h7 : 0 ≤ dd-121) (h8 : 0 ≤ e4-12) (h9 : 0 ≤ n4+m4-39) (h10 : 0 ≤ p-39) (h11 : 0 ≤ q4-2) : False := by
  cutSum (weight 5 h0), (weight 2 h1), (weight 2 h2), h3, h4, (weight 2 h5), (weight 2 h6), (weight 2 h7), (weight 2 h8), (weight 2 h9), (weight 5 h10), (weight 2 h11)

theorem cut46 {c d e4 g m4 n1 n4 p q1 q4 r9 t0 : Int}
    (h0 : 0 ≤ -3*c+4*p-g-152) (h1 : 0 ≤ -c+(1)) (h2 : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (h3 : 0 ≤ -p+2*q1-2*d-32) (h4 : 0 ≤ c+n1-31) (h5 : 0 ≤ c+n4-28) (h6 : 0 ≤ d-((1)+1)) (h7 : 0 ≤ e4-12) (h8 : 0 ≤ g-((0)+1)) (h9 : 0 ≤ m4-((8)+1)) (h10 : 0 ≤ q4-3) (h11 : 0 ≤ r9-34) (h12 : 0 ≤ t0-((195)+1)) : False := by
  cutSum (weight 3 h0), (weight 7 h1), (weight 8 h2), (weight 4 h3), (weight 8 h4), (weight 8 h5), (weight 8 h6), (weight 8 h7), (weight 3 h8), (weight 8 h9), (weight 8 h10), (weight 8 h11), (weight 8 h12)

theorem cut52 {c d dd e4 g m4 n0 n1 n4 p q1 q4 r9 t0 : Int}
    (h0 : 0 ≤ -3*c+4*p-g-152) (h1 : 0 ≤ -c+4*g) (h2 : 0 ≤ -c+dd-g-120) (h3 : 0 ≤ -n0+t0-3*p-d-32) (h4 : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+386) (h5 : 0 ≤ -p+2*q1-2*d-32) (h6 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (h7 : 0 ≤ c+n1-31) (h8 : 0 ≤ d) (h9 : 0 ≤ n4+m4-42) (h10 : 0 ≤ p-40) (h11 : 0 ≤ q4+e4-13) : False := by
  cutSum (weight 10 h0), (weight 9 h1), (weight 26 h2), (weight 26 h3), (weight 26 h4), (weight 13 h5), (weight 13 h6), (weight 26 h7), (weight 26 h8), (weight 26 h9), (weight 25 h10), (weight 26 h11)

theorem cut58 {c d dd e4 g m4 n0 n1 n4 p q1 q4 r9 t0 : Int}
    (h0 : 0 ≤ -3*c+4*p-g-152) (h1 : 0 ≤ -c+4*g) (h2 : 0 ≤ -c+dd-g-120) (h3 : 0 ≤ -n0+t0-3*p-d-32) (h4 : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+387) (h5 : 0 ≤ -p+2*q1-2*d-32) (h6 : 0 ≤ 3*c+2*n0+4*p+2*r9+2*d-2*dd-76) (h7 : 0 ≤ c+n1-31) (h8 : 0 ≤ d) (h9 : 0 ≤ n4+m4-43) (h10 : 0 ≤ p-40) (h11 : 0 ≤ q4+e4-13) : False := by
  cutSum (weight 10 h0), (weight 9 h1), (weight 26 h2), (weight 26 h3), (weight 26 h4), (weight 13 h5), (weight 13 h6), (weight 26 h7), (weight 26 h8), (weight 26 h9), (weight 25 h10), (weight 26 h11)
end Matmul4x4.Proofs.IntegerCuts
