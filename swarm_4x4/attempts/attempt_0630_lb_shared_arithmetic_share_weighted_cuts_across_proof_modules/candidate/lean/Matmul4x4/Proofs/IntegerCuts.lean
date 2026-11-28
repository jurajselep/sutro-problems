import Lean
namespace Matmul4x4.Proofs.IntegerCuts
theorem splitInteger (x b : Int)
    (left : 0 ≤ -x+b → False) (right : 0 ≤ x-(b+1) → False) : False := by
  by_cases h : x ≤ b
  · exact left (by omega)
  · exact right (by omega)

theorem weight (n : Nat) {x : Int} (h : 0 ≤ x) : 0 ≤ (n : Int)*x :=
  Int.mul_nonneg (Int.natCast_nonneg _) h

open Lean
private partial def sumProofs (terms : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  if terms.size = 1 then return terms[0]!
  let mid := terms.size / 2
  let left ← sumProofs (terms.extract 0 mid)
  let right ← sumProofs (terms.extract mid terms.size)
  `(Int.add_nonneg $left $right)

open Lean.Elab.Tactic in
elab "closeCut " h:ident : tactic => withMainContext do
  let proof ← getFVarId h
  liftMetaFinishingTactic fun goal =>
    Lean.Elab.Tactic.Omega.omega [mkFVar proof] goal

macro "cutSum " hs:term,+ : tactic => do
  let certificate ← sumProofs hs.getElems
  `(tactic| (have certificate := $certificate; closeCut certificate))
end Matmul4x4.Proofs.IntegerCuts
