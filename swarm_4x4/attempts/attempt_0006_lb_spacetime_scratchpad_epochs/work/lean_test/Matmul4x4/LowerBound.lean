import Matmul4x4.Locked.Spec

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec

def bestLBScore : Nat := 0

theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore := by
  intro p _
  exact Nat.zero_le _

end Matmul4x4.LowerBound
