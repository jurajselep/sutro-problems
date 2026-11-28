import Matmul4x4.Locked.Spec

namespace Matmul4x4.UpperBound

open Matmul4x4.Spec

def bestUBScore : Nat := 700

def bestProgram : Program := {
  inputs := [25, 14, 11, 6, 7, 12, 22, 19, 24, 23, 21, 20, 15, 13, 10, 5, 16, 29, 28, 1, 33, 30, 18, 2, 32, 37, 27, 3, 38, 31, 26, 17],
  ops := [
    .copy 1 1,
    .mul 34 1 25,
    .mul 4 1 15,
    .mul 8 1 7,
    .mul 9 1 24,
    .copy 1 2,
    .mul 2 1 13,
    .add 2 4 2,
    .mul 4 1 23,
    .add 9 9 4,
    .mul 4 1 14,
    .add 4 34 4,
    .mul 1 1 12,
    .add 8 8 1,
    .copy 1 3,
    .mul 3 1 21,
    .add 9 9 3,
    .mul 3 1 10,
    .add 2 2 3,
    .mul 3 1 22,
    .add 8 8 3,
    .mul 1 1 11,
    .add 3 4 1,
    .copy 1 17,
    .mul 4 1 5,
    .add 17 2 4,
    .mul 2 1 20,
    .add 34 9 2,
    .mul 2 1 19,
    .add 35 2 8,
    .mul 1 1 6,
    .add 36 3 1,
    .copy 1 26,
    .mul 2 1 5,
    .mul 3 1 6,
    .mul 8 1 19,
    .mul 9 1 20,
    .copy 1 27,
    .mul 4 1 10,
    .add 2 2 4,
    .mul 4 1 21,
    .add 9 9 4,
    .mul 4 1 22,
    .add 4 8 4,
    .mul 1 1 11,
    .add 8 3 1,
    .copy 1 18,
    .mul 3 1 13,
    .add 2 2 3,
    .mul 3 1 14,
    .add 8 8 3,
    .mul 3 1 23,
    .add 3 9 3,
    .mul 1 1 12,
    .add 4 4 1,
    .copy 1 28,
    .mul 9 1 24,
    .add 18 3 9,
    .mul 3 1 15,
    .add 26 2 3,
    .mul 2 1 7,
    .add 27 4 2,
    .mul 1 1 25,
    .add 28 8 1,
    .copy 1 29,
    .mul 2 1 15,
    .mul 3 1 25,
    .mul 8 1 24,
    .mul 9 1 7,
    .copy 1 30,
    .mul 4 1 13,
    .add 2 2 4,
    .mul 4 1 12,
    .add 9 9 4,
    .mul 4 1 14,
    .add 3 3 4,
    .mul 1 1 23,
    .add 8 8 1,
    .copy 1 37,
    .mul 4 1 10,
    .add 2 2 4,
    .mul 4 1 11,
    .add 3 3 4,
    .mul 4 1 22,
    .add 9 9 4,
    .mul 1 1 21,
    .add 4 8 1,
    .copy 1 31,
    .mul 8 1 5,
    .add 29 2 8,
    .mul 2 1 20,
    .add 30 4 2,
    .mul 2 1 19,
    .add 8 9 2,
    .mul 1 1 6,
    .add 9 3 1,
    .copy 1 38,
    .mul 5 1 5,
    .mul 2 1 19,
    .mul 6 1 6,
    .mul 3 1 20,
    .copy 1 32,
    .mul 4 1 10,
    .add 5 5 4,
    .mul 4 1 11,
    .add 6 6 4,
    .mul 4 1 21,
    .add 3 3 4,
    .mul 1 1 22,
    .add 2 2 1,
    .copy 1 33,
    .mul 4 1 23,
    .add 3 3 4,
    .mul 4 1 12,
    .add 2 2 4,
    .mul 4 1 13,
    .add 4 5 4,
    .mul 1 1 14,
    .add 5 6 1,
    .mul 1 16 7,
    .add 2 2 1,
    .mul 1 16 15,
    .add 4 4 1,
    .mul 1 16 24,
    .add 3 3 1,
    .mul 1 16 25,
    .add 1 5 1
  ],
  outputs := [1, 9, 28, 36, 2, 8, 27, 35, 3, 30, 18, 34, 4, 29, 26, 17]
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
