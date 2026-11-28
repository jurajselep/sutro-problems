import Matmul4x4.Locked.Spec

namespace Matmul4x4.UpperBound

open Matmul4x4.Spec

def bestUBScore : Nat := 690

def bestProgram : Program := {
  inputs := [24, 16, 7, 10, 21, 14, 12, 20, 23, 13, 11, 19, 22, 15, 6, 5, 25, 37, 29, 1, 33, 30, 28, 2, 38, 18, 27, 3, 32, 31, 17, 26],
  ops := [
    .mul 8 1 24,
    .mul 4 1 22,
    .mul 34 1 21,
    .mul 9 1 23,
    .mul 1 2 15,
    .add 4 4 1,
    .mul 1 2 13,
    .add 9 9 1,
    .mul 1 2 16,
    .add 8 8 1,
    .mul 1 2 14,
    .add 2 34 1,
    .mul 1 3 11,
    .add 9 9 1,
    .mul 1 3 6,
    .add 4 4 1,
    .mul 1 3 12,
    .add 2 2 1,
    .mul 1 3 7,
    .add 8 8 1,
    .copy 1 26,
    .mul 3 1 5,
    .add 26 4 3,
    .mul 3 1 19,
    .add 34 9 3,
    .copy 3 20,
    .mul 4 1 3,
    .add 35 2 4,
    .mul 1 1 10,
    .add 36 8 1,
    .copy 1 17,
    .mul 2 1 5,
    .mul 8 1 10,
    .mul 3 1 3,
    .mul 9 1 19,
    .copy 1 27,
    .mul 4 1 6,
    .add 2 2 4,
    .mul 4 1 11,
    .add 9 9 4,
    .mul 4 1 12,
    .add 3 3 4,
    .mul 1 1 7,
    .add 8 8 1,
    .copy 1 28,
    .mul 4 1 15,
    .add 2 2 4,
    .mul 4 1 16,
    .add 8 8 4,
    .mul 4 1 13,
    .add 4 9 4,
    .mul 1 1 14,
    .add 9 3 1,
    .copy 1 29,
    .mul 3 1 23,
    .add 17 4 3,
    .copy 3 22,
    .mul 4 1 3,
    .add 27 2 4,
    .copy 2 21,
    .mul 4 1 2,
    .add 28 9 4,
    .copy 4 24,
    .mul 1 1 4,
    .add 29 8 1,
    .copy 1 37,
    .mul 3 1 3,
    .mul 8 1 4,
    .mul 4 1 23,
    .mul 9 1 2,
    .copy 1 30,
    .mul 2 1 15,
    .add 2 3 2,
    .mul 3 1 14,
    .add 9 9 3,
    .mul 3 1 16,
    .add 3 8 3,
    .mul 1 1 13,
    .add 8 4 1,
    .copy 1 18,
    .mul 4 1 6,
    .add 2 2 4,
    .mul 4 1 7,
    .add 3 3 4,
    .mul 4 1 12,
    .add 9 9 4,
    .mul 1 1 11,
    .add 8 8 1,
    .copy 1 31,
    .mul 4 1 5,
    .add 18 2 4,
    .copy 2 19,
    .mul 4 1 2,
    .add 8 8 4,
    .mul 4 1 20,
    .add 9 9 4,
    .copy 4 10,
    .mul 1 1 4,
    .add 10 3 1,
    .copy 1 32,
    .mul 3 1 5,
    .mul 5 1 20,
    .mul 4 1 4,
    .mul 2 1 2,
    .copy 1 38,
    .mul 6 1 6,
    .add 6 3 6,
    .mul 3 1 7,
    .add 7 4 3,
    .mul 3 1 11,
    .add 2 2 3,
    .mul 1 1 12,
    .add 3 5 1,
    .copy 1 33,
    .mul 4 1 13,
    .add 2 2 4,
    .mul 4 1 14,
    .add 3 3 4,
    .mul 4 1 15,
    .add 4 6 4,
    .mul 1 1 16,
    .add 5 7 1,
    .mul 1 25 21,
    .add 3 3 1,
    .mul 1 25 22,
    .add 4 4 1,
    .mul 1 25 23,
    .add 2 2 1,
    .mul 1 25 24,
    .add 1 5 1
  ],
  outputs := [1, 10, 29, 36, 3, 9, 28, 35, 2, 8, 17, 34, 4, 18, 27, 26]
}

set_option maxRecDepth 200000 in
theorem bestProgram_score : scoreMatmul 4 bestProgram = some bestUBScore := rfl

set_option maxRecDepth 200000 in
theorem bestProgram_cost : bestProgram.cost = bestUBScore := rfl

theorem bestProgram_valid : ValidMatmul4x4 bestProgram := by
  unfold ValidMatmul4x4
  rw [bestProgram_score, bestProgram_cost]

theorem matmul_4x4_upper_bound : ∃ p : Program, ValidMatmul4x4 p ∧ p.cost ≤ bestUBScore := by
  refine ⟨bestProgram, bestProgram_valid, ?_⟩
  rw [bestProgram_cost]
  exact Nat.le_refl _

end Matmul4x4.UpperBound

#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound
