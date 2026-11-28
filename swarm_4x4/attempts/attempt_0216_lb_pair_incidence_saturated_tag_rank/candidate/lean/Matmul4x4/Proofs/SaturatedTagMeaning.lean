import Matmul4x4.Proofs.SaturatedTagCheck
import Matmul4x4.Proofs.AllPencilTags

namespace Matmul4x4.Proofs.SaturatedTagMeaning
open Pigeonhole Algebra CharacterIntersection AllOutputTags AllPencilTags SaturatedTagData SaturatedTagCheck

def matrix (w : Nat) : Matrix4 := fun i j => w.testBit (4*i.val+j.val)

def dot (t : Nat) (A : Matrix4) :=
  parity (finList 16) (fun s => t.testBit s.val && A (rowIndex s) (colIndex s))

private theorem par_small : ∀ a : Fin 16, par4 a.val =
    bxor (bxor (a.val.testBit 0) (a.val.testBit 1)) (bxor (a.val.testBit 2) (a.val.testBit 3)) := by decide

private theorem bits (n : Nat) : par4 n =
    bxor (bxor (n.testBit 0) (n.testBit 1)) (bxor (n.testBit 2) (n.testBit 3)) := by
  have small := par_small ⟨n%16,Nat.mod_lt _ (by decide)⟩
  change par4 (n%16) = _ at small
  simpa only [par4, Nat.mod_mod, show 16=2^4 by decide, Nat.testBit_mod_two_pow,
    Nat.reduceLT, decide_true, Bool.true_and] using small

private theorem mix (a b : Bool) : (a ^^ b)=bxor a b := by cases a <;> cases b <;> rfl

/-- The fast packed test is the actual binary matrix pairing on the sixteen output coordinates. -/
theorem word_pairing (t m : Nat) : hit t m = dot t (matrix m) := by
  simp only [hit,bits,mix,Nat.testBit_shiftRight,Nat.testBit_and,Nat.reduceAdd,dot,parity,
    finList16_explicit,List.foldr_cons,List.foldr_nil,rowIndex,colIndex,matrix,
    Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,bxor_assoc,bxor_false]

def frame (i : Nat) := catalogue[i]?.getD default

def soundAt (i : Fin 55) : Prop :=
  let e := frame i.val
  (∀ a b, matMul4 (matrix e.s) (matrix e.inv) a b = idMat4 a b) ∧
  (∀ a b, matMul4 (matrix e.inv) (matrix e.s) a b = idMat4 a b) ∧
  (∀ a b, leftBasis (matrix e.s) 0 a b = matrix e.s a b) ∧
  (∀ a b, leftBasis (matrix e.s) 1 a b = matrix e.x a b) ∧
  (∀ a b, leftBasis (matrix e.s) 2 a b = matrix e.y a b) ∧
  (∀ a b, leftBasis (matrix e.s) 3 a b = matrix e.z a b)

instance (i : Fin 55) : Decidable (soundAt i) := by unfold soundAt; dsimp only; infer_instance

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
theorem frames_sound : ∀ i : Fin 55, soundAt i := by decide +kernel

end Matmul4x4.Proofs.SaturatedTagMeaning
