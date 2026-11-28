"""Create bit-parallel lookup constants; their semantics are independently checked in Lean."""
from pathlib import Path
P=Path(__file__).resolve().parent.parent/'candidate/lean/Matmul4x4/Proofs/MajorLeafTables.lean'
iv=(0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
bit=lambda f,t: bool((f&t).bit_count()%2)
blocks=[sum(1<<(16*t+l) for t in range(16) for l in range(16) if all(not(bit(f,t) and not bit(l,iv[f])) or (n>>(f%4))&1 for f in range(4*k,4*k+4))) for k in range(4) for n in range(16)]
vis=[sum(1<<f for f in range(16) if bit(f,t)) for t in range(16)]
counts=[i.bit_count() for i in range(16)]
P.write_text('''import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.MajorLeafTables
open CharacterRows InversePairingCharacter
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

abbrev F := Fin 16
abbrev Nibble := Fin 4

/-- Four characters per block. Each of the 256 bits records the compatibility
of one pair (tag, inverse functional) with that block of major characters. -/
private def blocks : Array Nat := #[\n'''+',\n'.join('  '+str(x) for x in blocks)+''']

def cell (k : Nibble) (b : F) := blocks[16*k.val+b.val]?.getD 0

def point (k j : Nibble) : F := ⟨4*k.val+j.val, by have := k.isLt; have := j.isLt; omega⟩

theorem cell_spec : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      failed t l (point k j) = true → b.val.testBit j.val = true) := by decide

/-- The bit at f is its pairing with this tag. -/
def seen (t : F) : Nat := (#['''+','.join(map(str,vis))+'''] : Array Nat)[t.val]?.getD 0

theorem seen_spec : ∀ (t f : F), (seen t).testBit f.val = charBit f t := by decide

def pop4 (n : Nat) := (#['''+','.join(map(str,counts))+'''] : Array Nat)[n%16]?.getD 0

def pop (word : Nat) : Nat :=
  pop4 word + pop4 (word>>>4) + pop4 (word>>>8) + pop4 (word>>>12)

end Matmul4x4.Proofs.MajorLeafTables
''')
