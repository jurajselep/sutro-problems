import Matmul4x4.Locked.Spec

theorem shared_rank_one_identity (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    a0 * (b0 - (b2 + b3)) + a1 * (b1 - (b2 + b3))
      + (a2 + (a0 + a1)) * b2 + (a3 + (a0 + a1)) * b3
    = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
  omega

#print axioms shared_rank_one_identity
