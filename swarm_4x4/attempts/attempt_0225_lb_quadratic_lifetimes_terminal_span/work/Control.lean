import Matmul4x4.Proofs.TaggedCut

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.TaggedCut
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private def fixture : Program :=
  ⟨[3,8,9,14,4,17,21,28,2,12,23,39,7,13,22,29,1,5,10,6,26,19,18,11,20,24,37,27,32,31,30,38],
   [.mul 40 1 3,
    .mul 25 1 2,
    .mul 15 1 7,
    .mul 45 6 3,
    .mul 16 1 4,
    .copy 1 5,
    .mul 41 1 3,
    .mul 5 1 7,
    .mul 33 1 4,
    .mul 42 1 2,
    .copy 1 10,
    .mul 34 1 4,
    .mul 35 1 2,
    .mul 36 1 3,
    .mul 10 1 7,
    .copy 1 6,
    .mul 6 1 2,
    .mul 2 1 3,
    .copy 46 2,
    .mul 3 1 4,
    .mul 7 1 7,
    .copy 1 11,
    .mul 4 1 8,
    .add 11 2 4,
    .copy 2 17,
    .mul 4 1 2,
    .add 17 3 4,
    .copy 3 12,
    .mul 4 1 3,
    .add 12 6 4,
    .copy 4 13,
    .mul 1 1 4,
    .add 6 7 1,
    .copy 1 18,
    .mul 43 1 3,
    .mul 13 1 2,
    .mul 18 1 8,
    .mul 1 1 4,
    .add 7 10 1,
    .copy 1 19,
    .mul 10 1 3,
    .mul 19 1 8,
    .mul 44 1 2,
    .mul 1 1 4,
    .add 5 5 1,
    .copy 1 26,
    .mul 2 1 2,
    .add 2 16 2,
    .mul 16 1 3,
    .mul 3 1 8,
    .mul 1 1 4,
    .add 8 15 1,
    .copy 1 20,
    .mul 4 1 9,
    .add 20 3 4,
    .copy 3 21,
    .mul 4 1 3,
    .add 21 2 4,
    .copy 2 22,
    .mul 4 1 2,
    .add 22 8 4,
    .copy 4 23,
    .mul 1 1 4,
    .add 1 16 1,
    .add 23 25 1,
    .copy 1 24,
    .mul 15 1 3,
    .mul 24 1 4,
    .mul 8 1 9,
    .mul 1 1 2,
    .add 26 5 1,
    .copy 1 37,
    .mul 5 1 9,
    .mul 25 1 3,
    .mul 16 1 4,
    .mul 1 1 2,
    .add 7 7 1,
    .copy 1 27,
    .mul 4 1 4,
    .mul 3 1 3,
    .mul 9 1 9,
    .mul 1 1 2,
    .copy 2 38,
    .add 6 6 1,
    .mul 1 2 14,
    .add 1 9 1,
    .add 11 11 1,
    .copy 1 28,
    .copy 9 1,
    .mul 1 2 1,
    .add 1 3 1,
    .add 17 17 1,
    .copy 3 39,
    .mul 1 2 3,
    .add 1 4 1,
    .add 12 12 1,
    .copy 4 29,
    .mul 1 2 4,
    .copy 2 30,
    .add 6 6 1,
    .mul 1 2 14,
    .add 1 18 1,
    .add 1 5 1,
    .add 5 36 1,
    .mul 1 2 9,
    .add 1 25 1,
    .add 1 13 1,
    .add 13 34 1,
    .mul 1 2 4,
    .add 7 7 1,
    .mul 1 2 3,
    .copy 2 31,
    .add 1 43 1,
    .add 1 16 1,
    .add 16 35 1,
    .mul 1 2 9,
    .add 1 33 1,
    .add 1 15 1,
    .add 15 44 1,
    .mul 1 2 14,
    .add 1 19 1,
    .add 1 41 1,
    .add 8 8 1,
    .mul 1 2 3,
    .add 1 10 1,
    .add 1 24 1,
    .add 10 42 1,
    .mul 1 2 4,
    .add 2 26 1,
    .copy 1 32,
    .mul 3 1 3,
    .mul 9 1 9,
    .add 9 21 9,
    .mul 4 1 4,
    .mul 1 1 14,
    .add 1 20 1,
    .add 3 23 3,
    .add 1 40 1,
    .add 4 22 4,
    .add 2 2 45,
    .sub 2 2 46],
   [1,8,5,11,9,15,13,17,3,10,16,12,4,2,7,6]⟩

private def cutMem : Mem :=
  ((runOps (List.zip fixture.inputs (symbolicInputs 4)) 0 (fixture.ops.take 4)).getD ([],0)).1
private def post := fixture.ops.drop 4
private def result := (runOps cutMem 0 post).getD ([],0)

private def observe (q : QuadForm) (j : Nat) : Bool :=
  if j = 0 then q 0 16 else if j = 1 then q 0 19 else false
private def evidence : List (Nat → Bool) :=
  [observe (residual cutMem post 1), observe (residual cutMem post 2)]

theorem stress_control : 2 ≤ traceCount isQNonZero 25 cutMem post := by
  have hr : runOps cutMem 0 post = some result := by rfl
  refine residual_reads cutMem post fixture.outputs 25 hr observe (by funext j; simp [observe, qZero, portSpace]) ?linear ?free evidence ?pivots ?spans
  · intro q r
    funext j
    by_cases hj : j = 0
    · simp [observe, hj, qAdd, portSpace]
    · by_cases hj' : j = 1 <;> simp [observe, hj, hj', qAdd, portSpace, bxor_false]
  · intro d hd hf
    have hh : (carries post fixture.outputs).all
        (fun d => if d ≤ 25 ∨ (d ∈ fixture.outputs ∧ d ∉ post.map instDst) then
          ! (quadAt cutMem d 0 16 || quadAt cutMem d 0 19) else true) = true := by rfl
    have hz := List.all_eq_true.mp hh d hd
    simp only [ite_eq_left hf, Bool.not_or, Bool.and_eq_true] at hz
    funext j
    by_cases hj : j = 0
    · simpa [observe, hj, portSpace] using hz.1
    · by_cases hj' : j = 1
      · simpa [observe, hj, hj', portSpace] using hz.2
      · simp [observe, hj, hj', portSpace]
  · intro i j hi hj
    have h₁ : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    have h₂ : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl
  · intro w hw
    simp only [evidence, List.mem_cons, List.mem_nil_iff, or_false] at hw
    apply inSpan_mem
    rcases hw with rfl | rfl
    · exact List.mem_map.mpr ⟨1, by decide, rfl⟩
    · exact List.mem_map.mpr ⟨2, by decide, rfl⟩

#print axioms stress_control
