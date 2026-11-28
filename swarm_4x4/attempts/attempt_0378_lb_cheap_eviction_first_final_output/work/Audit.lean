import Matmul4x4.Proofs.BackwardQuadraticReads
import LastControl
import SparseControl
import MulControl
import ChainControl

open Matmul4x4.Spec
open Matmul4x4.Proofs.BackwardQuadraticReads
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.Pigeonhole

def atCut (p : Program) (n : Nat) : Mem :=
  ((runOps (List.zip p.inputs (symbolicInputs 4)) 0 (p.ops.take n)).getD ([], 0)).1

def firstProduct : Poly := [([0,16],1)]

example : memGet (atCut LastControl.bestProgram 2) 4 = some firstProduct := rfl
example : (atCut LastControl.bestProgram 3).any (fun av => av.2 == firstProduct) = false := rfl
example : memGet (atCut LastControl.bestProgram 5) 4 = some firstProduct := rfl
example : countGt 4 (allSrcs ((LastControl.bestProgram.ops.drop 3).take 3)) = 0 := rfl
example : demand ((LastControl.bestProgram.ops.drop 3).take 2) [4] = [2,4] := rfl

example : memGet (atCut SparseControl.bestProgram 4) 23 = some firstProduct := rfl
example : (atCut SparseControl.bestProgram 5).any (fun av => av.2 == firstProduct) = false := rfl
example : memGet (atCut SparseControl.bestProgram 7) 23 = some firstProduct := rfl
example : countGt 25 (allSrcs ((SparseControl.bestProgram.ops.drop 5).take 3)) = 0 := rfl
example : demand ((SparseControl.bestProgram.ops.drop 5).take 2) [23] = [25,23] := rfl
set_option maxRecDepth 200000 in
example : countGt 25 (allSrcs SparseControl.bestProgram.ops ++ SparseControl.bestProgram.outputs) = 13 := rfl

-- Cancel a pair of ports at the same high address and retain the cheap one.
example : demand [.sub 4 46 46, .add 3 4 2] [3] = [2] := rfl

#print axioms LastControl.bestProgram_valid
#print axioms SparseControl.bestProgram_valid
#print axioms parity_demand
#print axioms expensive_recovery_read

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.FourUse

def separatingCharacter (p : Poly) : Bool :=
  bxor (qOfPoly p 0 16) (qOfPoly p 0 1)

private theorem combine_character (a b c d : Bool) :
    bxor (bxor a b) (bxor c d) = bxor (bxor a c) (bxor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem character_add (x y : Poly) :
    separatingCharacter (polyAdd x y) = bxor (separatingCharacter x) (separatingCharacter y) := by
  unfold separatingCharacter
  rw [qOfPoly_polyAdd]
  exact combine_character _ _ _ _

private theorem character_sub (x y : Poly) :
    separatingCharacter (polySub x y) = bxor (separatingCharacter x) (separatingCharacter y) := by
  unfold separatingCharacter
  rw [qOfPoly_polySub]
  exact combine_character _ _ _ _

def positiveCut : Mem := [(4, [([0,1],1), ([0,16],1)]), (46, [([0,1],1)])]
def positiveAfter : Mem := memSet positiveCut 4 firstProduct
def positiveOps : List Inst := [.sub 4 4 46]

example : ∃ a pre i rest, 4 < a ∧ positiveOps = pre ++ i :: rest ∧
    a ∉ pre.map instDst ∧ instDst i ∈ demand rest [4] ∧
    a ∈ recoveryPorts i ∧ observe separatingCharacter positiveCut a = true := by
  have hr : runOps positiveCut 0 positiveOps = some (positiveAfter, 9) := rfl
  apply expensive_recovery_read separatingCharacter character_add character_sub
    positiveOps [4] 4 hr
  · intro pre i rest m₁ m₂ c₁ c₂ eq _ _ _ hmul
    have hi : i ∈ positiveOps := by rw [eq]; simp
    simp [positiveOps] at hi
    subst i
    contradiction
  · intro a ha hcheap
    change a ∈ [46,4] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · omega
    · rfl
  · intro a ha
    simpa using (Nat.le_of_eq (by simpa using ha : a = 4))
  · rfl

example : memGet (atCut MulControl.bestProgram 2) 4 = some firstProduct := rfl
example : (atCut MulControl.bestProgram 3).any (fun av => av.2 == firstProduct) = false := rfl
example : memGet (atCut MulControl.bestProgram 5) 4 = some firstProduct := rfl
example : countGt 4 (allSrcs ((MulControl.bestProgram.ops.drop 3).take 3)) = 0 := rfl
example : demand ((MulControl.bestProgram.ops.drop 3).take 2) [4] = [] := rfl
#print axioms MulControl.bestProgram_valid

def chainProduct : Poly := [([0,17],1)]
example : memGet (atCut ChainControl.bestProgram 14) 23 = some chainProduct := rfl
example : (atCut ChainControl.bestProgram 15).any (fun av => av.2 == chainProduct) = false := rfl
example : memGet (atCut ChainControl.bestProgram 17) 23 = some chainProduct := rfl
example : countGt 25 (allSrcs ((ChainControl.bestProgram.ops.drop 15).take 3)) = 0 := rfl

def expensiveValues (cap : Nat) (targets : List Nat) (m : Mem) : List Inst → List (Option Poly)
  | [] => (targets.filter (cap < ·)).map (memGet m)
  | i :: rest =>
    let reads := ((instSrcs i).filter (cap < ·)).map (memGet m)
    match stepInst m 0 i with
    | some (n,_) => reads ++ expensiveValues cap targets n rest
    | none => reads

def chainCut : Mem := atCut ChainControl.bestProgram 14
def chainTail : List Inst := ChainControl.bestProgram.ops.drop 14
def chainHigh := expensiveValues 25 ChainControl.bestProgram.outputs

set_option maxRecDepth 200000 in
example : chainHigh chainCut chainTail = chainHigh (memSet chainCut 23 []) chainTail := rfl

def chainOutput (m : Mem) : Option Poly := do
  let (f,_) ← runOps m 0 chainTail
  memGet f 11

set_option maxRecDepth 200000 in
example : chainOutput chainCut ≠ chainOutput (memSet chainCut 23 []) := by decide

#print axioms ChainControl.bestProgram_valid

set_option maxRecDepth 200000 in
example : chainOutput (memSet chainCut 23 []) =
    some (polySub ((expectedMatmulOutputs 4)[1]!) chainProduct) := rfl
