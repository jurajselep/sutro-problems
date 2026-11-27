import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.PairIncidence

open Algebra Pigeonhole

/-- Shift-and-reduce in the polynomial basis of GF(2)[X]/(X^4+X+1). -/
def xtime (a : Nat) : Nat :=
  (2 * a) ^^^ (if a.testBit 3 then 19 else 0)

def fmul (a b : Nat) : Nat :=
  (if b.testBit 0 then a else 0) ^^^
  (if b.testBit 1 then xtime a else 0) ^^^
  (if b.testBit 2 then xtime (xtime a) else 0) ^^^
  (if b.testBit 3 then xtime (xtime (xtime a)) else 0)

def specializedTag (x : Fin 16) : Nat :=
  (if x.val.testBit 0 then 9 else 0) ^^^
  (if x.val.testBit 1 then 4 else 0) ^^^
  (if x.val.testBit 2 then 2 else 0) ^^^
  (if x.val.testBit 3 then 1 else 0)

def specializedMatrix (i j : Fin 4) : Nat :=
  (if idMat4 i j then 9 else 0) ^^^
  (if compP1 i j then 4 else 0) ^^^
  (if compP2 i j then 2 else 0) ^^^
  (if compP3 i j then 1 else 0)

def leftFactor (i : Fin 4) : Nat := [9,4,2,1][i.val]!
def rightFactor (i : Fin 4) : Nat := [1,2,4,8][i.val]!

theorem specialized_tag_nonzero (x : Fin 16) (hx : x.val > 0) : specializedTag x ≠ 0 := by
  have h : (finList 16).all (fun x => decide (x.val > 0 → specializedTag x ≠ 0)) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ h x) hx

theorem specialized_factored (i j : Fin 4) :
    specializedMatrix i j = fmul (leftFactor i) (rightFactor j) := by
  have h : (finList 4).all (fun i => (finList 4).all (fun j =>
      decide (specializedMatrix i j = fmul (leftFactor i) (rightFactor j)))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h i) j)


end Matmul4x4.Proofs.PairIncidence

#print axioms Matmul4x4.Proofs.PairIncidence.specialized_tag_nonzero

#print axioms Matmul4x4.Proofs.PairIncidence.specialized_factored
