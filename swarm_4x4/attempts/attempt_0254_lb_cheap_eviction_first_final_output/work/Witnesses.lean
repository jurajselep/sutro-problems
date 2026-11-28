import Matmul4x4.UpperBound
import Matmul4x4.Proofs.DisplacedDemand

open Matmul4x4.Spec Matmul4x4.UpperBound
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.DisplacedDemand Matmul4x4.Proofs.Pigeonhole

def recovery : Program :=
  {bestProgram with ops := [.copy 44 1, .mul 1 1 3, .copy 40 1, .copy 1 44] ++ bestProgram.ops.drop 1}

def recreation : Program :=
  {bestProgram with ops := [.add 15 1 3, .mul 1 1 3, .copy 40 1, .sub 1 15 3] ++ bestProgram.ops.drop 1}

set_option maxRecDepth 200000 in
theorem recovery_valid : ValidMatmul4x4 recovery := rfl

set_option maxRecDepth 200000 in
theorem recreation_valid : ValidMatmul4x4 recreation := rfl

def atCut (p : Program) (n : Nat) : Mem :=
  ((runOps (List.zip p.inputs (symbolicInputs 4)) 0 (p.ops.take n)).getD ([], 0)).1

def displaced : Poly := [([16], 1)]

example : memGet (atCut recreation 1) 1 = some displaced := rfl
example : (atCut recreation 2).any (fun av => av.2 == displaced) = false := rfl
example : memGet (atCut recreation 4) 1 = some displaced := rfl
example : countGt 25 (allSrcs (recreation.ops.take 5)) = 0 := rfl

example : memGet (atCut recovery 2) 44 = some displaced := rfl
example : countGt 25 (allSrcs (recovery.ops.take 6)) = 1 := rfl
example : memGet (atCut recovery 4) 1 = some displaced := rfl

set_option maxRecDepth 200000 in
example : 1 ∈ demand recreation.outputs (recreation.ops.drop 4) := by decide

#print axioms recovery_valid
#print axioms recreation_valid
