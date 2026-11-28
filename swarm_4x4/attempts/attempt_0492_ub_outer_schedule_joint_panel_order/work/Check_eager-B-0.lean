import Matmul4x4.Locked.Spec

namespace Matmul4x4.UpperBound

open Matmul4x4.Spec

def bestUBScore : Nat := 700

def bestProgram : Program := {
  inputs := [15, 22, 12, 5, 23, 20, 7, 11, 25, 14, 13, 19, 24, 21, 6, 10, 16, 30, 18, 1, 38, 31, 29, 2, 37, 32, 28, 26, 34, 33, 27, 17],
  ops := [
    .copy 1 1,
    .mul 8 1 15,
    .mul 3 1 24,
    .mul 9 1 23,
    .mul 4 1 25,
    .copy 1 2,
    .mul 2 1 21,
    .add 2 3 2,
    .mul 3 1 14,
    .add 3 4 3,
    .mul 4 1 22,
    .add 4 8 4,
    .mul 1 1 20,
    .add 8 9 1,
    .copy 1 26,
    .mul 9 1 13,
    .add 9 3 9,
    .mul 3 1 6,
    .add 2 2 3,
    .mul 3 1 7,
    .add 3 8 3,
    .mul 1 1 12,
    .add 8 4 1,
    .copy 1 17,
    .mul 4 1 10,
    .add 26 2 4,
    .mul 2 1 19,
    .add 35 9 2,
    .mul 2 1 11,
    .add 36 3 2,
    .mul 1 1 5,
    .add 17 8 1,
    .copy 1 27,
    .mul 2 1 10,
    .mul 3 1 5,
    .mul 4 1 11,
    .mul 8 1 19,
    .copy 1 28,
    .mul 9 1 6,
    .add 9 2 9,
    .mul 2 1 13,
    .add 8 8 2,
    .mul 2 1 7,
    .add 2 4 2,
    .mul 1 1 12,
    .add 3 3 1,
    .copy 1 29,
    .mul 4 1 21,
    .add 9 9 4,
    .mul 4 1 22,
    .add 3 3 4,
    .mul 4 1 14,
    .add 8 8 4,
    .mul 1 1 20,
    .add 2 2 1,
    .copy 1 18,
    .mul 4 1 25,
    .add 27 8 4,
    .mul 4 1 24,
    .add 28 9 4,
    .mul 4 1 23,
    .add 18 2 4,
    .mul 1 1 15,
    .add 29 3 1,
    .copy 1 30,
    .mul 2 1 24,
    .mul 3 1 15,
    .mul 4 1 25,
    .mul 8 1 23,
    .copy 1 31,
    .mul 9 1 21,
    .add 9 2 9,
    .mul 2 1 20,
    .add 8 8 2,
    .mul 2 1 22,
    .add 2 3 2,
    .mul 1 1 14,
    .add 3 4 1,
    .copy 1 32,
    .mul 4 1 6,
    .add 9 9 4,
    .mul 4 1 12,
    .add 2 2 4,
    .mul 4 1 7,
    .add 4 8 4,
    .mul 1 1 13,
    .add 8 3 1,
    .copy 1 33,
    .mul 3 1 10,
    .add 30 9 3,
    .mul 3 1 19,
    .add 8 8 3,
    .mul 3 1 11,
    .add 31 4 3,
    .mul 1 1 5,
    .add 9 2 1,
    .copy 1 34,
    .mul 2 1 10,
    .mul 3 1 11,
    .mul 5 1 5,
    .mul 4 1 19,
    .copy 1 37,
    .mul 6 1 6,
    .add 6 2 6,
    .mul 2 1 12,
    .add 5 5 2,
    .mul 2 1 13,
    .add 2 4 2,
    .mul 1 1 7,
    .add 3 3 1,
    .copy 1 38,
    .mul 4 1 14,
    .add 2 2 4,
    .mul 4 1 20,
    .add 3 3 4,
    .mul 4 1 21,
    .add 4 6 4,
    .mul 1 1 22,
    .add 5 5 1,
    .mul 1 16 23,
    .add 3 3 1,
    .mul 1 16 24,
    .add 4 4 1,
    .mul 1 16 25,
    .add 2 2 1,
    .mul 1 16 15,
    .add 1 5 1
  ],
  outputs := [1, 9, 29, 17, 3, 31, 18, 36, 2, 8, 27, 35, 4, 30, 28, 26]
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
