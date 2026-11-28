import Matmul4x4.Proofs.SaturatedTagCheck
namespace Matmul4x4.Proofs.SaturatedTagCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768
theorem page11 : ∀ (a : Fin 256) (b : Fin 16), check (11*4096+a.val*16+b.val)=true := by decide +kernel
end Matmul4x4.Proofs.SaturatedTagCheck
