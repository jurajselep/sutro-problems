import Matmul4x4.UpperBound
import Matmul4x4.Proofs.BackwardLinearReads

open Matmul4x4.Spec Matmul4x4.UpperBound
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.BackwardLinearReads

private def move4 (a : Nat) : Nat := if a == 4 then 43 else a

private def move4Inst : Inst → Inst
  | .copy d s => .copy (move4 d) (move4 s)
  | .add d s t => .add (move4 d) (move4 s) (move4 t)
  | .sub d s t => .sub (move4 d) (move4 s) (move4 t)
  | .mul d s t => .mul (move4 d) (move4 s) (move4 t)

def encoded : Program :=
  { bestProgram with
    inputs := bestProgram.inputs.map move4
    ops := [.mul 15 1 7, .mul 16 1 43, .add 4 1 3, .mul 1 1 3,
      .copy 40 1, .sub 1 4 3, .mul 25 1 2] ++
      ((bestProgram.ops.drop 4).take 16).map move4Inst ++ bestProgram.ops.drop 20 }

def twoSpills : Program :=
  { bestProgram with
    ops := [.copy 44 1, .copy 45 3, .mul 1 1 3, .mul 3 3 5, .copy 40 1,
      .copy 41 3, .copy 1 44, .copy 3 45] ++
      (bestProgram.ops.drop 1).take 4 ++ bestProgram.ops.drop 6 }

set_option maxRecDepth 200000 in
theorem encoded_valid : ValidMatmul4x4 encoded := rfl

set_option maxRecDepth 200000 in
theorem twoSpills_valid : ValidMatmul4x4 twoSpills := rfl

set_option maxRecDepth 200000 in
example : encoded.cost = 693 := rfl

set_option maxRecDepth 200000 in
example : twoSpills.cost = 687 := rfl

def atCut (p : Program) (n : Nat) : Mem :=
  ((runOps (List.zip p.inputs (symbolicInputs 4)) 0 (p.ops.take n)).getD ([], 0)).1

def x : Poly := [([16], 1)]

example : memGet (atCut encoded 3) 1 = some x := rfl
example : (atCut encoded 4).any (fun av => av.2 == x) = false := rfl
example : memGet (atCut encoded 6) 1 = some x := rfl
example : countGt 4 (allSrcs ((encoded.ops.drop 4).take 3)) = 0 := rfl
example : linearDemand [1] ((encoded.ops.drop 4).take 2) = [4,3] := rfl
example : linearDemand [1,3] ((twoSpills.ops.drop 4).take 4) = [44,45] := rfl
example : countGt 25 (linearReadPorts ((twoSpills.ops.drop 4).take 4)) = 2 := rfl
example : demandedLinearPorts [1,3] ((twoSpills.ops.drop 4).take 4) = [44,45] := rfl

example : (encoded.ops.take 3).map Matmul4x4.Proofs.TierDecomp.instDst = [15,16,4] := rfl
example : memGet (atCut encoded 0) 4 = none := rfl

-- The last exact use contributes to the specified output polynomial.
set_option maxRecDepth 200000 in
example : scoreMatmul 4 { encoded with
    ops := encoded.ops.take 6 ++ [.sub 25 1 1] ++ encoded.ops.drop 7 } = none := rfl

#print axioms encoded_valid
#print axioms twoSpills_valid
