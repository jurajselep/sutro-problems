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

private def block0 := piece 0 58
private def state0 := advance init (bestProgram.ops.take 0)
private def rows0 : List Nat := [0, 1, 3, 6, 7, 14, 21, 28, 32, 36, 39, 41, 49, 57, 66, 70, 71, 74]
private def cols0 : List (List Monom) := [[[16]], [[0]], [[8]], [[4]], [[17]], [[18]], [[19]], [[23]], [[5]], [[9]], [[13]], [[22]], [[21]], [[20]], [[24]], [[6]], [[4, 16]], [[14]]]
private theorem certificate0 : Certificate 4 [] state0.1 block0 18 := by
  exact sampled _ rows0 cols0 (by decide) (by decide) (by decide) (by decide)

private def block1 := piece 58 137
private def state1 := advance init (bestProgram.ops.take 58)
private def rows1 : List Nat := [0, 1, 2, 4, 5, 6, 11, 13, 21, 29, 31, 32, 39, 44, 46, 48, 49, 52, 53, 60, 61, 62, 64, 65, 68, 69, 73, 74, 78, 86, 88, 89, 90, 91]
private def cols1 : List (List Monom) := [[[13, 20], [14, 24]], [[24]], [[10]], [[8, 16], [9, 20]], [[25]], [[6]], [[14]], [[26]], [[27]], [[31]], [[2, 27]], [[7]], [[11]], [[15]], [[30]], [[1, 22], [2, 26]], [[2, 26]], [[5, 22], [6, 26]], [[5, 22]], [[9, 22], [10, 26]], [[10, 26]], [[29]], [[4, 17], [6, 25]], [[6, 25]], [[0, 17], [1, 21]], [[0, 17]], [[9, 21], [10, 25]], [[10, 25]], [[28]], [[0, 16], [2, 24]], [[0, 16]], [[8, 16]], [[13, 20]], [[13, 21]]]
private theorem certificate1 : Certificate 4 bestProgram.outputs state1.1 block1 34 := by
  exact sampled _ rows1 cols1 (by decide) (by decide) (by decide) (by decide)

private def block2 := piece 21 25
private def state2 := advance init (bestProgram.ops.take 21)
private def rows2 : List Nat := [0, 1, 2, 3, 4]
private def cols2 : List (List Monom) := [[[0, 19]], [[1, 23]], [[23]], [[5]], [[4, 19]]]
private theorem certificate2 : Certificate 4 [] state2.1 block2 5 := by
  exact sampled _ rows2 cols2 (by decide) (by decide) (by decide) (by decide)

private def blocks : List (List Inst × Nat) := [(block0, 18), (block1, 34)]
private theorem certified : Partition 4 bestProgram.outputs init.1 init.2 blocks :=
  ⟨certificate0, state1.1, state1.2, rfl,
    certificate1, _, _, rfl, trivial⟩

theorem frozen_joint_imports : 44 ≤ importCount 4 bestProgram.ops :=
  program_budget bestProgram 4 blocks rfl certified

theorem frozen_five_obligations : 1 ≤ importCount 4 block2 :=
  window_budget (m := state2.1) (c := state2.2)
    (f := (advance state2 block2).1) (cf := (advance state2 block2).2) rfl certificate2

#print axioms frozen_joint_imports
#print axioms frozen_five_obligations

private def controlPre : List Inst :=
  [.copy 104 4, .mul 4 1 2, .copy 100 4, .copy 4 104, .mul 101 1 2, .mul 102 3 4]
private def controlWindow (instruction : Inst) : List Inst :=
  [.mul 101 1 2, .mul 102 3 4, instruction, .copy 103 4]
private def controlPost : List Inst := .copy 4 104 :: bestProgram.ops
private def controlProgram (instruction : Inst) : Program :=
  { bestProgram with ops := controlPre ++ (controlWindow instruction ++ controlPost) }
private def controlCut := advance init controlPre
private def reload : Inst := .copy 4 100
private def recompute : Inst := .mul 4 1 2

theorem valid_reload : ValidMatmul4x4 (controlProgram reload) := by rfl
theorem valid_recompute : ValidMatmul4x4 (controlProgram recompute) := by rfl
theorem reload_score : (controlProgram reload).cost = 720 := by decide
theorem recompute_score : (controlProgram recompute).cost = 713 := by decide

private theorem reload_certificate : Certificate 4 [] controlCut.1 (controlWindow reload) 5 := by
  exact sampled 5 [0, 1, 2, 3, 4] [[[16]], [[8]], [[0]], [[4]], [[8,16]]]
    (by decide) (by decide) (by decide) (by decide)

theorem control_forces_import : 1 ≤ importCount 4 (controlWindow reload) :=
  valid_window_budget valid_reload rfl rfl reload_certificate

theorem recompute_no_import : importCount 4 (controlWindow recompute) = 0 := rfl

theorem recompute_cannot_certify_five :
    ¬ Certificate 4 [] controlCut.1 (controlWindow recompute) 5 := by
  intro h
  have hc := valid_window_budget valid_recompute rfl
    (show runOps init.1 init.2 controlPre = some controlCut from rfl) h
  rw [recompute_no_import] at hc
  omega

#print axioms control_forces_import
#print axioms recompute_cannot_certify_five

private def crossingValues : List Poly :=
  demands 4 [] controlCut.1 (controlWindow reload)

theorem five_distinct_crossing_values :
    crossingValues.length = 5 ∧
    (∀ i j : Fin crossingValues.length, i ≠ j →
      nthDef [] crossingValues i.val ≠ nthDef [] crossingValues j.val) ∧
    ∀ i : Fin crossingValues.length,
      nthDef [] crossingValues i.val ∈ demands 4 [] init.1 controlPre ∧
      nthDef [] crossingValues i.val ∈ demands 4 [] controlCut.1 (controlWindow reload) ∧
      nthDef [] crossingValues i.val ∈ demands 4 [] controlCut.1 (controlWindow recompute) := by
  refine ⟨rfl, by decide, ?_⟩
  have seen : ∀ i : Fin crossingValues.length,
      (demands 4 [] init.1 controlPre).contains (nthDef [] crossingValues i.val) = true ∧
      (demands 4 [] controlCut.1 (controlWindow reload)).contains (nthDef [] crossingValues i.val) = true ∧
      (demands 4 [] controlCut.1 (controlWindow recompute)).contains (nthDef [] crossingValues i.val) = true := by
    decide
  intro i
  obtain ⟨hpre, hr, hc⟩ := seen i
  exact ⟨List.contains_iff_mem.mp hpre, List.contains_iff_mem.mp hr, List.contains_iff_mem.mp hc⟩

theorem frozen_import_count : importCount 4 bestProgram.ops = 44 := rfl

#print axioms five_distinct_crossing_values
