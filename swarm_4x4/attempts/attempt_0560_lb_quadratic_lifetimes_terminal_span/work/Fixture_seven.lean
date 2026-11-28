import Matmul4x4.Proofs.UnopenedFlattening

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.UnopenedFlattening
namespace FlatteningFixture_seven

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def form (mask : Nat) : LinVec := fun i => mask.testBit i.val
private def outputMask (mask : Nat) (i : Fin 16) : Bool := mask.testBit i.val
private def unopened : LinVec := form 127
private def products : List TaggedProduct := [
  ⟨form 14, form 286261248, outputMask 1⟩,
  ⟨form 13, form 285278208, outputMask 1⟩,
  ⟨form 11, form 269549568, outputMask 1⟩,
  ⟨form 7, form 17891328, outputMask 1⟩,
  ⟨form 14, form 572522496, outputMask 2⟩,
  ⟨form 13, form 570556416, outputMask 2⟩,
  ⟨form 11, form 539099136, outputMask 2⟩,
  ⟨form 7, form 35782656, outputMask 2⟩,
  ⟨form 14, form 1145044992, outputMask 4⟩,
  ⟨form 13, form 1141112832, outputMask 4⟩,
  ⟨form 11, form 1078198272, outputMask 4⟩,
  ⟨form 7, form 71565312, outputMask 4⟩,
  ⟨form 14, form 2290089984, outputMask 8⟩,
  ⟨form 13, form 2282225664, outputMask 8⟩,
  ⟨form 11, form 2156396544, outputMask 8⟩,
  ⟨form 7, form 143130624, outputMask 8⟩,
  ⟨form 224, form 286261248, outputMask 16⟩,
  ⟨form 208, form 285278208, outputMask 16⟩,
  ⟨form 176, form 269549568, outputMask 16⟩,
  ⟨form 112, form 17891328, outputMask 16⟩,
  ⟨form 224, form 572522496, outputMask 32⟩,
  ⟨form 208, form 570556416, outputMask 32⟩,
  ⟨form 176, form 539099136, outputMask 32⟩,
  ⟨form 112, form 35782656, outputMask 32⟩,
  ⟨form 224, form 1145044992, outputMask 64⟩,
  ⟨form 208, form 1141112832, outputMask 64⟩,
  ⟨form 176, form 1078198272, outputMask 64⟩,
  ⟨form 112, form 71565312, outputMask 64⟩,
  ⟨form 224, form 2290089984, outputMask 128⟩,
  ⟨form 208, form 2282225664, outputMask 128⟩,
  ⟨form 176, form 2156396544, outputMask 128⟩,
  ⟨form 112, form 143130624, outputMask 128⟩,
  ⟨form 3584, form 286261248, outputMask 256⟩,
  ⟨form 3328, form 285278208, outputMask 256⟩,
  ⟨form 2816, form 269549568, outputMask 256⟩,
  ⟨form 1792, form 17891328, outputMask 256⟩,
  ⟨form 3584, form 572522496, outputMask 512⟩,
  ⟨form 3328, form 570556416, outputMask 512⟩,
  ⟨form 2816, form 539099136, outputMask 512⟩,
  ⟨form 1792, form 35782656, outputMask 512⟩,
  ⟨form 3584, form 1145044992, outputMask 1024⟩,
  ⟨form 3328, form 1141112832, outputMask 1024⟩,
  ⟨form 2816, form 1078198272, outputMask 1024⟩,
  ⟨form 1792, form 71565312, outputMask 1024⟩,
  ⟨form 3584, form 2290089984, outputMask 2048⟩,
  ⟨form 3328, form 2282225664, outputMask 2048⟩,
  ⟨form 2816, form 2156396544, outputMask 2048⟩,
  ⟨form 1792, form 143130624, outputMask 2048⟩,
  ⟨form 57344, form 286261248, outputMask 4096⟩,
  ⟨form 53248, form 285278208, outputMask 4096⟩,
  ⟨form 45056, form 269549568, outputMask 4096⟩,
  ⟨form 28672, form 17891328, outputMask 4096⟩,
  ⟨form 57344, form 572522496, outputMask 8192⟩,
  ⟨form 53248, form 570556416, outputMask 8192⟩,
  ⟨form 45056, form 539099136, outputMask 8192⟩,
  ⟨form 28672, form 35782656, outputMask 8192⟩,
  ⟨form 57344, form 1145044992, outputMask 16384⟩,
  ⟨form 53248, form 1141112832, outputMask 16384⟩,
  ⟨form 45056, form 1078198272, outputMask 16384⟩,
  ⟨form 28672, form 71565312, outputMask 16384⟩,
  ⟨form 57344, form 2290089984, outputMask 32768⟩,
  ⟨form 53248, form 2282225664, outputMask 32768⟩,
  ⟨form 45056, form 2156396544, outputMask 32768⟩,
  ⟨form 28672, form 143130624, outputMask 32768⟩
]
private def u (i : Fin 16) : Fin 32 := ([4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 3, 3, 3, 3] : List (Fin 32))[i.val]!
private def row (i : Fin 16) : Fin 32 := ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List (Fin 32))[i.val]!
private def out (i : Fin 16) : Fin 16 := ([4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 0, 1, 2, 3] : List (Fin 16))[i.val]!

private theorem validInput : ∀ i, unopened (u i) = true := by decide
private theorem distinctRows : ∀ i j, row i = row j → i = j := by decide
private theorem columns : ∀ i (j : Fin 32),
    totalColumn products (u i) (out i) j = unitVec (row i) j := by decide
theorem observed_touching : touching unopened products = 32 := by decide
theorem observed_double : double unopened products = 0 := by decide

theorem fixture_floor : 16 ≤ touching unopened products := by
  have h := touching_quota unopened products u row out validInput distinctRows
    (fun i => funext (columns i))
  rw [observed_double] at h
  omega

#print axioms fixture_floor

end FlatteningFixture_seven
