import Matmul4x4.Locked.Spec

theorem innerShear (aₚ a_q bₚ b_q : Int) :
    aₚ * (bₚ - b_q) + (a_q + aₚ) * b_q = aₚ * bₚ + a_q * b_q := by
  rw [Int.mul_sub, Int.add_mul]
  omega

#print axioms innerShear

theorem opposedShear (aₚ a_q bₚ b_q : Int) :
    aₚ * (bₚ + b_q) + (a_q - aₚ) * b_q = aₚ * bₚ + a_q * b_q := by
  rw [Int.mul_add, Int.sub_mul]
  omega

#print axioms opposedShear
