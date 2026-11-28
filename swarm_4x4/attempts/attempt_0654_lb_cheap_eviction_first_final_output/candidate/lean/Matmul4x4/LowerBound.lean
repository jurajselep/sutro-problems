import Matmul4x4.Proofs.AddressLayerDual

namespace Matmul4x4.LowerBound
open Matmul4x4.Spec Matmul4x4.Proofs

def bestLBScore : Nat := 450

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore :=
  AddressLayerDual.cost_ge_450 p hv

end Matmul4x4.LowerBound
