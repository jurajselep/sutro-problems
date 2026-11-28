import Matmul4x4.Proofs.FourMaskData
namespace Matmul4x4.Proofs.FourMaskData
open FourMaskSound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem registered : ∀ (i : F), 0<i → ∀ (j : F), i<j → ∀ (k : F), j<k → ∀ (l : F), k<l →
    (atFour i j k l).exc=key i j k l := by decide +kernel
end Matmul4x4.Proofs.FourMaskData
