import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec Matmul4x4.Proofs.SpaceTime

/-- Unconditional Lean-verified lower bound on 4x4 matmul cost (`302`). -/
def bestLBScore : Nat := 302

theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore :=
  matmul4x4_cost_ge_302

end Matmul4x4.LowerBound
