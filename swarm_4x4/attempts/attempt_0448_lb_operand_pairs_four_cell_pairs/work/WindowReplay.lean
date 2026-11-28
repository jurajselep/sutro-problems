import Matmul4x4.Proofs.OperandWindows
import Matmul4x4.UpperBound

open Matmul4x4.Spec Matmul4x4.Proofs
open Pigeonhole Algebra OperandWindows
open Matmul4x4.UpperBound

private theorem nth_map {α β : Type} (f : α → β) (xs : List α)
    (a : α) (b : β) (i : Nat) (hi : i < xs.length) :
    nthDef b (xs.map f) i = f (nthDef a xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem sampledBy (ds : List LinVec) (rows : List Nat)
    (evaluation : Nat → LinVec → Bool)
    (hz : ∀ j, evaluation j vZero = false)
    (ha : ∀ j x y, evaluation j (vAdd x y) = bxor (evaluation j x) (evaluation j y))
    (hpositions : ∀ i : Fin rows.length, nthDef 0 rows i.val < ds.length)
    (hidentity : ∀ i j : Fin rows.length,
      evaluation j.val (nthDef vZero ds (nthDef 0 rows i.val)) = (i.val == j.val)) :
    ContainsPivots ds rows.length := by
  refine ⟨rows.map (nthDef vZero ds), by simp, ?_,
    evaluation, hz, ha, ?_⟩
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, h⟩ := exists_nthDef_of_mem 0 rows ha
    rw [← h]
    exact inSpan_mem linXorMod ds (nthDef_mem _ _ _ (hpositions ⟨i, hi⟩))
  · intro i j hi hj
    rw [nth_map (nthDef vZero ds) rows 0 vZero i hi]
    exact hidentity ⟨i, hi⟩ ⟨j, hj⟩

private theorem sampled (ds : List LinVec) (rows : List Nat) (cols : List (Fin 32))
    (hpositions : ∀ i : Fin rows.length, nthDef 0 rows i.val < ds.length)
    (hidentity : ∀ i j : Fin rows.length,
      nthDef vZero ds (nthDef 0 rows i.val) (nthDef 0 cols j.val) = (i.val == j.val)) :
    ContainsPivots ds rows.length :=
  sampledBy ds rows (fun j v => v (nthDef 0 cols j)) (fun _ => rfl) (fun _ _ _ => rfl)
    hpositions hidentity

private def init : Mem × Nat := (List.zip bestProgram.inputs (symbolicInputs 4), 0)
private def piece (l r : Nat) : List Inst := (bestProgram.ops.drop l).take (r-l)
private def advance (state : Mem × Nat) (ops : List Inst) : Mem × Nat :=
  (runOps state.1 state.2 ops).getD ([], 0)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private def state0 : Mem × Nat := init
private def block0 := piece 0 6
private def state1 := advance state0 block0
private theorem block0_run : runOps state0.1 state0.2 block0 = some state1 := by rfl
private theorem block0_independent : ContainsPivots (demands 4 state0.1 block0) 5 := by
  exact sampled _ [1, 6, 3, 0, 7] [0, 4, 8, 16, 17] (by decide) (by decide)
private def block1 := piece 6 13
private def state2 := advance state1 block1
private theorem block1_run : runOps state1.1 state1.2 block1 = some state2 := by rfl
private theorem block1_independent : ContainsPivots (demands 4 state1.1 block1) 5 := by
  exact sampled _ [10, 2, 4, 0, 5] [0, 4, 8, 17, 18] (by decide) (by decide)
private def block2 := piece 13 33
private def state3 := advance state2 block2
private theorem block2_run : runOps state2.1 state2.2 block2 = some state3 := by rfl
private theorem block2_independent : ContainsPivots (demands 4 state2.1 block2) 10 := by
  exact sampled _ [4, 6, 10, 2, 12, 14, 0, 1, 15, 8] [0, 4, 5, 8, 9, 13, 18, 19, 22, 23] (by decide) (by decide)
private def block3 := piece 33 39
private def state4 := advance state3 block3
private theorem block3_run : runOps state3.1 state3.2 block3 = some state4 := by rfl
private theorem block3_independent : ContainsPivots (demands 4 state3.1 block3) 5 := by
  exact sampled _ [1, 6, 4, 5, 0] [5, 9, 13, 21, 22] (by decide) (by decide)
private def block4 := piece 39 65
private def state5 := advance state4 block4
private theorem block4_run : runOps state4.1 state4.2 block4 = some state5 := by rfl
private theorem block4_independent : ContainsPivots (demands 4 state4.1 block4) 10 := by
  exact sampled _ [2, 14, 8, 18, 4, 16, 5, 0, 12, 19] [5, 6, 9, 10, 13, 14, 20, 21, 24, 25] (by decide) (by decide)
private def block5 := piece 65 72
private def state6 := advance state5 block5
private theorem block5_run : runOps state5.1 state5.2 block5 = some state6 := by rfl
private theorem block5_independent : ContainsPivots (demands 4 state5.1 block5) 5 := by
  exact sampled _ [7, 1, 4, 0, 5] [6, 10, 14, 25, 26] (by decide) (by decide)
private def block6 := piece 72 129
private def state7 := advance state6 block6
private theorem block6_run : runOps state6.1 state6.2 block6 = some state7 := by rfl
private theorem block6_independent : ContainsPivots (demands 4 state6.1 block6) 12 := by
  exact sampled _ [7, 13, 1, 15, 3, 17, 0, 4, 30, 24, 18, 11] [6, 7, 10, 11, 14, 15, 26, 27, 28, 29, 30, 31] (by decide) (by decide)
private def block7 := piece 129 137
private def state8 := advance state7 block7
private theorem block7_run : runOps state7.1 state7.2 block7 = some state8 := by rfl
private theorem block7_independent : ContainsPivots (demands 4 state7.1 block7) 0 := by
  exact sampled _ [] [] (by decide) (by decide)
private def blocks : List (List Inst × Nat) := [(block0, 5), (block1, 5), (block2, 10), (block3, 5), (block4, 10), (block5, 5), (block6, 12), (block7, 0)]
private theorem certified : Certified 4 init.1 init.2 blocks :=
  ⟨block0_independent, state1.1, state1.2, block0_run, ⟨block1_independent, state2.1, state2.2, block1_run, ⟨block2_independent, state3.1, state3.2, block2_run, ⟨block3_independent, state4.1, state4.2, block3_run, ⟨block4_independent, state5.1, state5.2, block4_run, ⟨block5_independent, state6.1, state6.2, block5_run, ⟨block6_independent, state7.1, state7.2, block6_run, ⟨block7_independent, state8.1, state8.2, block7_run, trivial⟩⟩⟩⟩⟩⟩⟩⟩
theorem frozen_window_imports : 24 ≤ importCount 4 bestProgram.ops := by
  exact valid_partition_budget bestProgram 4 blocks rfl certified

#eval importCount 4 bestProgram.ops
#print axioms frozen_window_imports

private def overlapPrefix (extra : Nat) : List Inst := [
  .mul 110 1 2, .mul 110 3 4, .add 1 1 extra, .mul 110 1 2,
  .mul 110 8 9, .mul 110 1 2, .sub 1 1 extra, .mul 110 1 3, .mul 110 2 4]

private def overlapProgram (extra : Nat) : Program :=
  { bestProgram with ops := overlapPrefix extra ++ bestProgram.ops }

theorem independent_valid : ValidMatmul4x4 (overlapProgram 8) := by rfl
theorem dependent_valid : ValidMatmul4x4 (overlapProgram 2) := by rfl

private def controlCut (extra : Nat) := advance init ((overlapPrefix extra).take 4)
private def controlWindow (extra : Nat) := (overlapPrefix extra).drop 4

private def overlapEval (j : Nat) (v : LinVec) : Bool :=
  if j = 4 then bxor (v 16) (v 1) else v (nthDef 0 [0, 4, 1, 8] j)

private theorem overlapEval_zero (j : Nat) : overlapEval j vZero = false := by
  by_cases h : j = 4 <;> simp only [overlapEval, h, vZero] <;> rfl

private theorem overlapEval_add (j : Nat) (v w : LinVec) :
    overlapEval j (vAdd v w) = bxor (overlapEval j v) (overlapEval j w) := by
  by_cases h : j = 4
  · simp only [overlapEval, h, ite_true, vAdd]
    cases v 16 <;> cases v 1 <;> cases w 16 <;> cases w 1 <;> rfl
  · simp [overlapEval, h, vAdd]

theorem independent_overlap_import : 1 ≤ importCount 4 (controlWindow 8) := by
  have hrun : runOps (controlCut 8).1 (controlCut 8).2 (controlWindow 8) =
      some (advance (controlCut 8) (controlWindow 8)) := by rfl
  have hbefore : runOps init.1 init.2 ((overlapPrefix 8).take 4) = some (controlCut 8) := by rfl
  have hdeg := LoomisWhitney.runOps_preserves_validDeg _ hbefore
    (fun a v hm => (SpaceTime.initMem_validDeg_and_qZero bestProgram.inputs a v hm).1)
  have hp : ContainsPivots (demands 4 (controlCut 8).1 (controlWindow 8)) 5 := by
    exact sampledBy _ [3, 5, 0, 1, 2] overlapEval overlapEval_zero overlapEval_add
      (by decide) (by decide)
  exact window_budget hrun hdeg hp

example : importCount 4 (controlWindow 8) = 1 := by rfl
example : importCount 4 (controlWindow 2) = 0 := by rfl

#print axioms independent_overlap_import
#print axioms independent_valid
#print axioms dependent_valid

theorem dependent_overlap_no_rank_five :
    ¬ ContainsPivots (demands 4 (controlCut 2).1 (controlWindow 2)) 5 := by
  intro hp
  have hrun : runOps (controlCut 2).1 (controlCut 2).2 (controlWindow 2) =
      some (advance (controlCut 2) (controlWindow 2)) := by rfl
  have hbefore : runOps init.1 init.2 ((overlapPrefix 2).take 4) = some (controlCut 2) := by rfl
  have hdeg := LoomisWhitney.runOps_preserves_validDeg _ hbefore
    (fun a v hm => (SpaceTime.initMem_validDeg_and_qZero bestProgram.inputs a v hm).1)
  have h := window_budget hrun hdeg hp
  have hz : importCount 4 (controlWindow 2) = 0 := rfl
  omega

#print axioms dependent_overlap_no_rank_five
#print axioms reserved_cell_budget
#print axioms cheap_product_budget
