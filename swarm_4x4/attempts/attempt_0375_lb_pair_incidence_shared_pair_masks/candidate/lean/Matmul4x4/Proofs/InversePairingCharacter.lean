import Matmul4x4.Proofs.LeafCharacterInverses
import Matmul4x4.Proofs.InverseLeaf

namespace Matmul4x4.Proofs.InversePairingCharacter
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf
abbrev F := Fin 16
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Field inversion in the companion basis x⁴+x+1, with zero sent to zero. -/
def inverseCode (f : F) : F :=
  (#[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8] : Array F)[f.val]?.getD 0

theorem inverseCode_spec : ∀ f : F, 0<f.val → ∀ i j : Fin 4,
    matMul4 (f16Mat f) (f16Mat (inverseCode f)) i j = idMat4 i j := by decide

private def bit (f : F) (i : Nat) := f.val.testBit i
private def scaled (b : Bool) (q : QuadForm) : QuadForm := if b then q else qZero

private theorem form_entries : ∀ (f : F) (i j : Fin 32),
    let x := inverseCode f
    invForm f i j = qAdd (qAdd (scaled (bit x 0) (invForm 1)) (scaled (bit x 1) (invForm 9)))
      (qAdd (scaled (bit x 2) (invForm 13)) (scaled (bit x 3) (invForm 15))) i j := by decide

private def pack (a b c d : Bool) : F :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,
   by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

private theorem bitDot : ∀ (x : F) (a b c d : Bool),
    bxor (bxor (bit x 0 && a) (bit x 1 && b)) (bxor (bit x 2 && c) (bit x 3 && d)) =
      charBit (pack a b c d) x := by decide

private def eval (u v : LinVec) (q : QuadForm) := pairing v (applyForm q u)
private theorem eval_add (u v : LinVec) (a b : QuadForm) :
    eval u v (qAdd a b) = bxor (eval u v a) (eval u v b) := by
  unfold eval
  rw [applyForm_add,pairing_add]

private theorem eval_scaled (u v : LinVec) (s : Bool) (q : QuadForm) :
    eval u v (scaled s q) = (s && eval u v q) := by
  cases s
  · simp [eval, scaled, applyForm, pairing, qZero]
  · rfl

/-- For fixed operand directions the same four bits describe the inverse
pairing at every character. The basis forms use indices 1, 9, 13 and 15:
their field inverses are 1, 2, 4 and 8. -/
def functional (u v : LinVec) : F :=
  pack (eval u v (invForm 1)) (eval u v (invForm 9)) (eval u v (invForm 13)) (eval u v (invForm 15))

theorem pairing_as_character (u v : LinVec) (f : F) :
    pairing v (applyForm (invForm f) u) = charBit (functional u v) (inverseCode f) := by
  let x := inverseCode f
  have decomp : invForm f =
      qAdd (qAdd (scaled (bit x 0) (invForm 1)) (scaled (bit x 1) (invForm 9)))
        (qAdd (scaled (bit x 2) (invForm 13)) (scaled (bit x 3) (invForm 15))) :=
    funext (fun i => funext (fun j => form_entries f i j))
  change eval u v (invForm f) = _
  rw [decomp,eval_add,eval_add,eval_add,eval_scaled,eval_scaled,eval_scaled,eval_scaled]
  exact bitDot x _ _ _ _

def failed (t l f : F) : Bool := charBit f t && !(charBit l (inverseCode f))
def failures (t l : F) : Nat := sumList (fun f => b2n (failed t l f)) (finList 16)

/-- Every nonzero row tag has at least two failures for every possible
common inverse functional, including the zero functional. -/
theorem minimum_failures : ∀ t l : F, 0<t.val → 2≤failures t l := by decide

theorem degree_one_failures (u v : LinVec) (t : F) (ht : 0<t.val) :
    2 ≤ sumList (fun f => b2n (charBit f t && !(pairing v (applyForm (invForm f) u)))) (finList 16) := by
  simp only [pairing_as_character]
  exact minimum_failures t _ ht

/-- Exactly two of the sixteen candidate functionals attain the minimum
for each nonzero tag. The remaining multiplicities are 4, 5, 4, and 1. -/
theorem histogram : ∀ t : F, 0<t.val →
    let count := fun n => (finList 16).countP (fun l => failures t l == n)
    count 2 = 2 ∧ count 3=4 ∧ count 4=5 ∧ count 5=4 ∧ count 8=1 := by decide

end Matmul4x4.Proofs.InversePairingCharacter
