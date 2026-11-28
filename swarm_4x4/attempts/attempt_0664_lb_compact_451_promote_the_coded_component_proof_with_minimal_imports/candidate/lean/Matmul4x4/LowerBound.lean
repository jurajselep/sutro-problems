import Matmul4x4.Proofs.Component450

namespace Matmul4x4.LowerBound
open Matmul4x4.Spec Matmul4x4.Proofs

def bestLBScore : Nat := 451

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore :=
  Component450.cost_ge_451 p hv

end Matmul4x4.LowerBound
