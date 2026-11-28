import Matmul4x4.Proofs.MajorLeafMaskData
import Matmul4x4.Proofs.FourMaskWords
namespace Matmul4x4.Proofs.MajorLeafTables
def wordFailure (t l f : F) :=
  (FourMaskSound.vmask t).testBit f.val && !(FourMaskSound.dmask l).testBit f.val
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cell_word : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      wordFailure t l (point k j) = true → b.val.testBit j.val = true) := by decide +kernel
end Matmul4x4.Proofs.MajorLeafTables
