import Matmul4x4.Proofs.FourMaskData
namespace Matmul4x4.Proofs.FourMaskData
open FourMaskSound FourMaskCheck
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem index2 : ∀ (j k l : F), 0∉[(2:F),j,k,l] → [(2:F),j,k,l].Nodup →
    (atFour 2 j k l).exc=key 2 j k l := by decide +kernel
end Matmul4x4.Proofs.FourMaskData
