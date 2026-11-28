import Matmul4x4.Proofs.Component451

namespace Matmul4x4.LowerBound
open Matmul4x4.Spec Matmul4x4.Proofs

def bestLBScore : Nat := 452

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore :=
  Component451.cost_ge_452 p hv

end Matmul4x4.LowerBound
