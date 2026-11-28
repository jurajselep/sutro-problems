import Matmul4x4.Proofs.OrderedResidency

open Matmul4x4.Proofs.OrderedResidency

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

example : ∀ (j : Fin 16) (a b : Fin 12), (expectedValue j).alternating a b =
    (decide (j.val < 2) &&
      ((decide (a.val < 4) && (b.val == a.val + 4 + 4 * j.val)) ||
       (decide (b.val < 4) && (a.val == b.val + 4 + 4 * j.val)))) := by decide

#print axioms Matmul4x4.Proofs.OrderedResidency.step_maps
#print axioms Matmul4x4.Proofs.OrderedResidency.occupied_step
#print axioms Matmul4x4.Proofs.OrderedResidency.path_price
