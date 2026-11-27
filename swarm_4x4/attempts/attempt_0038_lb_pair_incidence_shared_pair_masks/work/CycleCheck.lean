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
  ((a == c && d.val == a.val ^^^ b.val) || (b == d && c.val == a.val ^^^ b.val)) ||
  (finList 16).any (fun f => bad4 f a b c d)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

private def cycleCheckRow (a : Fin 16) : Bool :=
  (finList 16).all (fun b => (finList 16).all (fun c => (finList 16).all (cycleCheck4 a b c)))

private theorem cycleCheckRow0 : cycleCheckRow 0 = true := by decide
private theorem cycleCheckRow1 : cycleCheckRow 1 = true := by decide
private theorem cycleCheckRow2 : cycleCheckRow 2 = true := by decide
private theorem cycleCheckRow3 : cycleCheckRow 3 = true := by decide
private theorem cycleCheckRow4 : cycleCheckRow 4 = true := by decide
private theorem cycleCheckRow5 : cycleCheckRow 5 = true := by decide
private theorem cycleCheckRow6 : cycleCheckRow 6 = true := by decide
private theorem cycleCheckRow7 : cycleCheckRow 7 = true := by decide
private theorem cycleCheckRow8 : cycleCheckRow 8 = true := by decide
private theorem cycleCheckRow9 : cycleCheckRow 9 = true := by decide
private theorem cycleCheckRow10 : cycleCheckRow 10 = true := by decide
private theorem cycleCheckRow11 : cycleCheckRow 11 = true := by decide
private theorem cycleCheckRow12 : cycleCheckRow 12 = true := by decide
private theorem cycleCheckRow13 : cycleCheckRow 13 = true := by decide
private theorem cycleCheckRow14 : cycleCheckRow 14 = true := by decide
private theorem cycleCheckRow15 : cycleCheckRow 15 = true := by decide

private theorem cycleCheckRow_all (a : Fin 16) : cycleCheckRow a = true := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
      a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst a
  · exact cycleCheckRow0
  · exact cycleCheckRow1
  · exact cycleCheckRow2
  · exact cycleCheckRow3
  · exact cycleCheckRow4
  · exact cycleCheckRow5
  · exact cycleCheckRow6
  · exact cycleCheckRow7
  · exact cycleCheckRow8
  · exact cycleCheckRow9
  · exact cycleCheckRow10
  · exact cycleCheckRow11
  · exact cycleCheckRow12
  · exact cycleCheckRow13
  · exact cycleCheckRow14
  · exact cycleCheckRow15

theorem cycle_tags (a b c d : Fin 16)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hgood : ∀ f, bad4 f a b c d = false) :
    (a = c ∧ d.val = a.val ^^^ b.val) ∨ (b = d ∧ c.val = a.val ^^^ b.val) := by
  have h := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (cycleCheckRow_all a) b) c) d
  have hz : (finList 16).any (fun f => bad4 f a b c d) = false :=
    List.any_eq_false.mpr (fun f _ => by simp [hgood])
  simpa [cycleCheck4, ha, hb, hc, hd, hab, hbc, hcd, hda, hz] using h

end Matmul4x4.Proofs.PairIncidence
