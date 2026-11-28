import Matmul4x4.Locked.Spec

open Matmul4x4.Spec

def witness : Program where
  inputs := [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
  ops := [
    .mul 40 5 24,
    .mul 56 6 28,
    .add 40 40 56,
    .mul 56 7 32,
    .add 40 40 56,
    .mul 41 1 21,
    .mul 56 5 25,
    .add 41 41 56,
    .mul 56 6 29,
    .add 41 41 56,
    .mul 56 7 33,
    .add 41 41 56,
    .mul 42 1 22,
    .mul 56 5 26,
    .add 42 42 56,
    .mul 56 6 30,
    .add 42 42 56,
    .mul 56 7 34,
    .add 42 42 56,
    .mul 43 1 23,
    .mul 56 5 27,
    .add 43 43 56,
    .mul 56 6 31,
    .add 43 43 56,
    .mul 56 7 35,
    .add 43 43 56,
    .mul 44 8 20,
    .mul 56 9 24,
    .add 44 44 56,
    .mul 56 10 28,
    .add 44 44 56,
    .mul 56 11 32,
    .add 44 44 56,
    .mul 45 8 21,
    .mul 56 9 25,
    .add 45 45 56,
    .mul 56 10 29,
    .add 45 45 56,
    .mul 56 11 33,
    .add 45 45 56,
    .mul 46 8 22,
    .mul 56 9 26,
    .add 46 46 56,
    .mul 56 10 30,
    .add 46 46 56,
    .mul 56 11 34,
    .add 46 46 56,
    .mul 47 8 23,
    .mul 56 9 27,
    .add 47 47 56,
    .mul 56 10 31,
    .add 47 47 56,
    .mul 56 11 35,
    .add 47 47 56,
    .mul 48 12 20,
    .mul 56 13 24,
    .add 48 48 56,
    .mul 56 14 28,
    .add 48 48 56,
    .mul 56 15 32,
    .add 48 48 56,
    .mul 49 12 21,
    .mul 56 13 25,
    .add 49 49 56,
    .mul 56 14 29,
    .add 49 49 56,
    .mul 56 15 33,
    .add 49 49 56,
    .mul 50 12 22,
    .mul 56 13 26,
    .add 50 50 56,
    .mul 56 14 30,
    .add 50 50 56,
    .mul 56 15 34,
    .add 50 50 56,
    .mul 51 12 23,
    .mul 56 13 27,
    .add 51 51 56,
    .mul 56 14 31,
    .add 51 51 56,
    .mul 56 15 35,
    .add 51 51 56,
    .mul 52 16 20,
    .mul 56 17 24,
    .add 52 52 56,
    .mul 56 18 28,
    .add 52 52 56,
    .mul 56 19 32,
    .add 52 52 56,
    .mul 53 16 21,
    .mul 56 17 25,
    .add 53 53 56,
    .mul 56 18 29,
    .add 53 53 56,
    .mul 56 19 33,
    .add 53 53 56,
    .mul 54 16 22,
    .mul 56 17 26,
    .add 54 54 56,
    .mul 56 18 30,
    .add 54 54 56,
    .mul 56 19 34,
    .add 54 54 56,
    .mul 55 16 23,
    .mul 56 17 27,
    .add 55 55 56,
    .mul 56 18 31,
    .add 55 55 56,
    .mul 56 19 35,
    .add 55 55 56,
    .copy 2 20,
    .add 3 1 2,
    .copy 4 40,
    .copy 1 2,
    .sub 1 3 2,
    .mul 3 1 2,
    .add 4 4 3]
  outputs := [4, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem witness_valid : ValidMatmul4x4 witness := by
  unfold ValidMatmul4x4
  decide
example : witness.cost = 1454 := by decide

def sources : Inst → List Nat
  | .copy _ s => [s]
  | .add _ s t | .sub _ s t | .mul _ s t => [s, t]

def destination : Inst → Nat
  | .copy d _ | .add d _ _ | .sub d _ _ | .mul d _ _ => d

example : (witness.ops.take 113).all (fun i => destination i != 1) = true := by decide
example : witness.ops[113] = .copy 1 2 := by decide
example : ((witness.ops.drop 113).flatMap sources).all (· ≤ 4) = true := by decide

def afterOverwrite : Mem :=
  ((runOps (List.zip witness.inputs (symbolicInputs 4)) 0 (witness.ops.take 114)).getD ([], 0)).1

example : ([1, 2, 3, 4].map (memGet afterOverwrite)).contains (some [([0], 1)]) = false := by decide

def afterReconstruction : Mem :=
  ((runOps afterOverwrite 0 [.sub 1 3 2]).getD ([], 0)).1

example : memGet afterReconstruction 1 = some [([0], 1)] := by decide

#print axioms witness_valid
