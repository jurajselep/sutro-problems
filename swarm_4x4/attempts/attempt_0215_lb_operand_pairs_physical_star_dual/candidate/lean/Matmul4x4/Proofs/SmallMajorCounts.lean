import Matmul4x4.Proofs.PhysicalMajorCuts

namespace Matmul4x4.Proofs.SmallMajorTags
open Pigeonhole MajorLeafTables MajorLeafCatalogue
abbrev F := Fin 16
def population : Nat → Nat
  | 0|1 => 0 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 11 | _ => 16
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
def check (m : Major) := if has m 0 || 6<size m then true else decide (pop (tags m)≤population (size m))
end Matmul4x4.Proofs.SmallMajorTags
