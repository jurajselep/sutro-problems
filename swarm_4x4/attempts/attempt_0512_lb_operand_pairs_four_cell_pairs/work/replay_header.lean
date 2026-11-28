import Matmul4x4.Proofs.JointOperandWindows
import Matmul4x4.UpperBound

open Matmul4x4.Spec Matmul4x4.Proofs
open Pigeonhole Algebra JointOperandWindows
open DependencyPaths (portSpace)
open Matmul4x4.UpperBound

private def parity (p : Poly) : List Monom → Bool
  | [] => false
  | m :: ms => bxor (coeffMod2 m p) (parity p ms)

private theorem parity_xor (f x y : Poly) (ms : List Monom)
    (h : ∀ m, coeffMod2 m f = bxor (coeffMod2 m x) (coeffMod2 m y)) :
    parity f ms = bxor (parity x ms) (parity y ms) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [parity, h, ih]
    generalize coeffMod2 m x = a
    generalize coeffMod2 m y = b
    generalize parity x ms = c
    generalize parity y ms = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def projection (columns : List (List Monom)) : Projection where
  observe p j := parity p (nthDef [] columns j)
  add x y := by
    funext j
    exact parity_xor _ x y _ (fun m => coeffMod2_polyAddSign m x y 1 intOdd_one_mul)
  sub x y := by
    funext j
    exact parity_xor _ x y _ (fun m => coeffMod2_polyAddSign m x y (-1) intOdd_neg)

private theorem nth_map {α β : Type} (f : α → β) (xs : List α)
    (a : α) (b : β) (i : Nat) (hi : i < xs.length) :
    nthDef b (xs.map f) i = f (nthDef a xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem nth_outside {α : Type} (xs : List α) (d : α) (i : Nat)
    (hi : xs.length ≤ i) : nthDef d xs i = d := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih i (by simpa using hi)

private theorem sampled {outs : List Nat} {m : Mem} {ops : List Inst} (count : Nat)
    (rows : List Nat) (cols : List (List Monom)) (hlen : rows.length = count)
    (positions : ∀ i : Fin rows.length, nthDef 0 rows i.val < (demands 4 outs m ops).length)
    (identity : ∀ i j : Fin rows.length,
      parity (nthDef [] (demands 4 outs m ops) (nthDef 0 rows i.val)) (nthDef [] cols j.val) =
        (i.val == j.val))
    (kills : ∀ (i : Fin (births 4 m ops).length) (j : Fin cols.length),
      parity (nthDef [] (births 4 m ops) i.val) (nthDef [] cols j.val) = false) :
    Certificate 4 outs m ops count := by
  let P := projection cols
  let readAt := fun i => P.observe (nthDef [] (demands 4 outs m ops) i)
  refine ⟨P, ?_, rows.map readAt, by simp [hlen], ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, heq⟩ := exists_nthDef_of_mem [] _ hv
    funext j
    change parity v (nthDef [] cols j) = false
    by_cases hj : j < cols.length
    · rw [← heq]
      exact kills ⟨i, hi⟩ ⟨j, hj⟩
    · rw [nth_outside _ _ _ (by omega)]
      rfl
  · intro v hv
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, hrow⟩ := exists_nthDef_of_mem 0 rows ha
    rw [← heq]
    apply inSpan_mem portSpace
    apply List.mem_map_of_mem
    rw [← hrow]
    exact nthDef_mem _ _ _ (positions ⟨i, hi⟩)
  · intro i j hi hj
    rw [← hlen] at hi hj
    rw [nth_map _ _ 0 _ i hi]
    exact identity ⟨i, hi⟩ ⟨j, hj⟩

private def init : Mem × Nat := (List.zip bestProgram.inputs (symbolicInputs 4), 0)
private def piece (lo end_ : Nat) : List Inst :=
  (bestProgram.ops.drop lo).take (end_ - lo)
private def advance (state : Mem × Nat) (ops : List Inst) : Mem × Nat :=
  (runOps state.1 state.2 ops).getD ([],0)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
