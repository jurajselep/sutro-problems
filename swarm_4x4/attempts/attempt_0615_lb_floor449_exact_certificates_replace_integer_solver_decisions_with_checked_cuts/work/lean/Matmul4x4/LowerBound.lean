import Matmul4x4.Proofs.FiveOccupancyParity
import Matmul4x4.Proofs.EndpointBox6x34832
import Matmul4x4.Proofs.IntegerCertificateTree
import Matmul4x4.Proofs.ClosedCycleTiers
import Matmul4x4.Proofs.DirectionInventory
import Matmul4x4.Proofs.ClosedPairClass

namespace Matmul4x4.LowerBound
open Matmul4x4.Spec Matmul4x4.Proofs

def bestLBScore : Nat := 449

/-- Every valid program exceeds the four reduced cost-448 profiles. -/
theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore :=
  FourMaskOutcome.cost_ge_449_of_last FiveOccupancyParity.no_five p hv

end Matmul4x4.LowerBound
