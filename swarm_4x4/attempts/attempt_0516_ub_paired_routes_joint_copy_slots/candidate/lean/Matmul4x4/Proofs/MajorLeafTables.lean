import Matmul4x4.Proofs.MajorLeafMaskData
import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.MajorLeafTables
open CharacterRows InversePairingCharacter
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

theorem cell_spec : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      failed t l (point k j) = true → b.val.testBit j.val = true) := by decide

/-- The bit at f is its pairing with this tag. -/
theorem seen_spec : ∀ (t f : F), (seen t).testBit f.val = charBit f t := by decide

end Matmul4x4.Proofs.MajorLeafTables
