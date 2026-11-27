import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec Matmul4x4.Proofs.FourUse

/-- Unconditional Lean-verified lower bound on 4x4 matmul cost (`363`). -/
def bestLBScore : Nat := 363

theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore :=
  matmul4x4_cost_ge_363

end Matmul4x4.LowerBound
