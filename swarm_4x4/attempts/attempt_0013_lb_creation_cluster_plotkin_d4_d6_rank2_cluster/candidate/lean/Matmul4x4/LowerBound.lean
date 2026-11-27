import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.CreationCluster

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec Matmul4x4.Proofs.CreationCluster

/-- Unconditional Lean-verified lower bound on 4x4 matmul cost (`366`). -/
def bestLBScore : Nat := 366

theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore :=
  matmul4x4_cost_ge_366

end Matmul4x4.LowerBound
