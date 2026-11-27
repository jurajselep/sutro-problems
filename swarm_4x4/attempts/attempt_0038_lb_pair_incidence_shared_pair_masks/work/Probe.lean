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


def selected4 (f a b c d : Fin 16) : Nat :=
  b2n (CharacterRows.charBit f a) + 2 * b2n (CharacterRows.charBit f b) +
    4 * b2n (CharacterRows.charBit f c) + 8 * b2n (CharacterRows.charBit f d)

def bad4 (f a b c d : Fin 16) : Bool :=
  [3, 6, 9, 12, 15].contains (selected4 f a b c d)

def pfaffian4 (a b c d : Fin 16) : Nat :=
  fmul (specializedTag a) (specializedTag c) ^^^ fmul (specializedTag b) (specializedTag d)

def cycleCheck4 (a b c d : Fin 16) : Bool :=
  a == 0 || b == 0 || c == 0 || d == 0 ||
  a == b || b == c || c == d || d == a ||
  pfaffian4 a b c d != 0 || (finList 16).any (fun f => bad4 f a b c d)

#eval ((finList 16).flatMap fun a => (finList 16).flatMap fun b => (finList 16).flatMap fun c =>
  (finList 16).filterMap fun d => if cycleCheck4 a b c d then none else some (a,b,c,d)).take 5
#eval (specializedTag 1, specializedTag 2, specializedTag 3, pfaffian4 1 2 3 2)
#eval (finList 16).map (fun f => selected4 f 1 2 3 2)
end Matmul4x4.Proofs.PairIncidence
