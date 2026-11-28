import Matmul4x4.Locked.Spec

namespace CyclicProbe

theorem three_channel_identity (a0 a1 a2 b0 b1 b2 : Int) :
    (a0 + a1) * (b1 - b2) + (a1 + a2) * (b1 - b0)
      + (a0 + a1 + a2) * (b0 - b1 + b2)
      = a0 * b0 + a1 * b1 + a2 * b2 := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
  omega

#print axioms three_channel_identity

end CyclicProbe
