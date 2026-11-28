import Matmul4x4.LowerBound

open Matmul4x4.Spec Matmul4x4.LowerBound

example : bestLBScore = 440 := rfl
example : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ 440 :=
  matmul_4x4_lower_bound

#print axioms Matmul4x4.LowerBound.matmul_4x4_lower_bound
