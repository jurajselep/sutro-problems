import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.FieldSpecialization

open Algebra CharacterRows Pigeonhole

/-- Shift and reduce in the polynomial basis of GF(2)[X]/(X^4+X+1). -/
def xtime (a : Nat) : Nat :=
  (2 * a) ^^^ (if a.testBit 3 then 19 else 0)

def fmul (a b : Nat) : Nat :=
  (if b.testBit 0 then a else 0) ^^^
  (if b.testBit 1 then xtime a else 0) ^^^
  (if b.testBit 2 then xtime (xtime a) else 0) ^^^
  (if b.testBit 3 then xtime (xtime (xtime a)) else 0)

private def specialize (a b c d : Bool) : Nat :=
  ((if a then 9 else 0) ^^^ (if b then 4 else 0)) ^^^
  ((if c then 2 else 0) ^^^ (if d then 1 else 0))

def weight (t : Fin 16) : Nat :=
  specialize (charBit 1 t) (charBit 2 t) (charBit 4 t) (charBit 8 t)

theorem weight_nonzero (t : Fin 16) (h : t ≠ 0) : weight t ≠ 0 := by
  have hall : (finList 16).all (fun t => decide (t ≠ 0 → weight t ≠ 0)) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ hall t) h

def weightedForm (rows : List Row) (i j : Fin 32) : Nat :=
  rows.foldr (fun r acc => (if wedge r.u r.v i j then weight r.tag else 0) ^^^ acc) 0

def target (i j : Fin 32) : Nat :=
  specialize (omegaMat4 idMat4 i j) (omegaMat4 compP1 i j)
    (omegaMat4 compP2 i j) (omegaMat4 compP3 i j)

private theorem specialize_step (a b c d e a' b' c' d' : Bool) :
    specialize (if a then bxor e a' else a') (if b then bxor e b' else b')
      (if c then bxor e c' else c') (if d then bxor e d' else d') =
    (if e then specialize a b c d else 0) ^^^ specialize a' b' c' d' := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl

private theorem weightedForm_eq (rows : List Row) (i j : Fin 32) :
    weightedForm rows i j =
      specialize (selectedForm 1 rows i j) (selectedForm 2 rows i j)
      (selectedForm 4 rows i j) (selectedForm 8 rows i j) := by
  induction rows with
  | nil => simp [weightedForm, selectedForm, specialize, qZero]
  | cons r rows ih =>
    have h (f : Fin 16) : selectedForm f (r :: rows) i j =
        if charBit f r.tag then bxor (wedge r.u r.v i j) (selectedForm f rows i j)
        else selectedForm f rows i j := by
      cases hb : charBit f r.tag <;> simp [selectedForm, hb, qAdd]
    rw [h, h, h, h, specialize_step]
    change (if wedge r.u r.v i j then weight r.tag else 0) ^^^ weightedForm rows i j = _
    rw [ih]
    rfl

/-- The same tags specialize the four binary pencil forms simultaneously.
    This equality is entrywise, with addition represented by XOR. -/
theorem weightedForm_target (rows : List Row)
    (h : ∀ f : Fin 16, selectedForm f rows = omegaMat4 (f16Mat f)) (i j : Fin 32) :
    weightedForm rows i j = target i j := by
  rw [weightedForm_eq, h, h, h, h]
  rfl

def leftFactor (i : Fin 4) : Nat := [9,4,2,1][i.val]!
def rightFactor (j : Fin 4) : Nat := [1,2,4,8][j.val]!

/-- The four inner-index blocks of the specialized target each have rank two. -/
def factoredBlock (a b : Fin 32) : Nat :=
  if ha : a.val < 16 then
    if 16 ≤ b.val ∧ a.val % 4 = (b.val - 16) / 4 then
      fmul (leftFactor ⟨a.val / 4, by omega⟩) (rightFactor ⟨b.val % 4, by omega⟩)
    else 0
  else
    if hb : b.val < 16 then
      if b.val % 4 = (a.val - 16) / 4 then
        fmul (leftFactor ⟨b.val / 4, by omega⟩) (rightFactor ⟨a.val % 4, by omega⟩)
      else 0
    else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem target_factored (i j : Fin 32) : target i j = factoredBlock i j := by
  have h : (finList 32).all (fun i => (finList 32).all (fun j =>
    decide (target i j = factoredBlock i j))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h i) j)

end Matmul4x4.Proofs.FieldSpecialization
