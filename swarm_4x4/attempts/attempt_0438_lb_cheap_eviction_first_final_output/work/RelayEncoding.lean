import Matmul4x4.Proofs.LastEntryRead
open Matmul4x4.Spec Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.LastEntryRead

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace RelayEncoding

def control : Program := {
  inputs := [1, 3, 5, 29, 16, 17, 18, 33, 19, 20, 21, 37, 38, 39, 40, 41, 2, 7, 10, 13, 4, 8, 11, 14, 6, 9, 12, 15, 22, 55, 56, 57]
  ops := [
    .add 16 16 19,
    .copy 1 1,
    .copy 2 2,
    .mul 23 1 2,
    .copy 3 3,
    .copy 4 4,
    .mul 24 3 4,
    .add 23 23 24,
    .copy 5 5,
    .copy 6 6,
    .mul 24 5 6,
    .add 68 23 24,
    .copy 7 7,
    .mul 23 1 7,
    .copy 8 8,
    .mul 24 3 8,
    .add 23 23 24,
    .copy 9 9,
    .mul 24 5 9,
    .add 23 23 24,
    .copy 10 10,
    .mul 24 1 10,
    .copy 11 11,
    .mul 25 3 11,
    .add 24 24 25,
    .copy 12 12,
    .mul 25 5 12,
    .add 84 24 25,
    .copy 13 13,
    .mul 1 1 13,
    .copy 14 14,
    .mul 3 3 14,
    .add 1 1 3,
    .copy 3 15,
    .mul 5 5 3,
    .add 1 1 5,
    .copy 5 16,
    .mul 16 19 2,
    .mul 15 5 2,
    .sub 15 15 16,
    .copy 16 17,
    .mul 17 16 4,
    .add 15 15 17,
    .copy 17 18,
    .mul 18 17 6,
    .add 15 15 18,
    .mul 24 19 7,
    .mul 18 5 7,
    .sub 18 18 24,
    .mul 24 16 8,
    .add 18 18 24,
    .mul 24 17 9,
    .add 18 18 24,
    .mul 25 19 10,
    .mul 24 5 10,
    .sub 24 24 25,
    .mul 25 16 11,
    .add 24 24 25,
    .mul 25 17 12,
    .add 24 24 25,
    .mul 25 19 13,
    .mul 5 5 13,
    .sub 5 5 25,
    .mul 16 16 14,
    .add 5 5 16,
    .mul 16 17 3,
    .add 5 5 16,
    .copy 16 19,
    .mul 17 16 2,
    .copy 19 20,
    .mul 20 19 4,
    .add 17 17 20,
    .copy 20 21,
    .mul 21 20 6,
    .add 17 17 21,
    .mul 21 16 7,
    .mul 25 19 8,
    .add 21 21 25,
    .mul 25 20 9,
    .add 128 21 25,
    .mul 21 16 10,
    .mul 25 19 11,
    .add 21 21 25,
    .mul 25 20 12,
    .add 21 21 25,
    .mul 16 16 13,
    .mul 19 19 14,
    .add 16 16 19,
    .mul 19 20 3,
    .add 16 16 19,
    .copy 19 38,
    .mul 2 19 2,
    .copy 20 39,
    .mul 4 20 4,
    .add 2 2 4,
    .copy 4 40,
    .mul 6 4 6,
    .add 2 2 6,
    .mul 6 19 7,
    .mul 7 20 8,
    .add 6 6 7,
    .mul 7 4 9,
    .add 6 6 7,
    .mul 7 19 10,
    .mul 8 20 11,
    .add 7 7 8,
    .mul 8 4 12,
    .add 7 7 8,
    .mul 8 19 13,
    .mul 9 20 14,
    .add 8 8 9,
    .mul 3 4 3,
    .add 3 8 3,
    .copy 4 29,
    .copy 8 22,
    .mul 9 4 8,
    .add 9 68 9,
    .copy 10 55,
    .mul 11 4 10,
    .add 11 23 11,
    .copy 12 56,
    .mul 13 4 12,
    .add 13 84 13,
    .copy 14 57,
    .mul 4 4 14,
    .add 1 1 4,
    .copy 4 33,
    .mul 19 4 8,
    .add 15 15 19,
    .mul 19 4 10,
    .add 18 18 19,
    .mul 19 4 12,
    .add 19 24 19,
    .mul 4 4 14,
    .add 4 5 4,
    .copy 5 37,
    .mul 20 5 8,
    .add 17 17 20,
    .mul 20 5 10,
    .add 20 128 20,
    .mul 22 5 12,
    .add 21 21 22,
    .mul 5 5 14,
    .add 5 16 5,
    .copy 16 41,
    .mul 8 16 8,
    .add 2 2 8,
    .mul 8 16 10,
    .add 6 6 8,
    .mul 8 16 12,
    .add 7 7 8,
    .mul 8 16 14,
    .add 3 3 8
  ]
  outputs := [9, 11, 13, 1, 15, 18, 19, 4, 17, 20, 21, 5, 2, 6, 7, 3]
}

theorem control_score : scoreMatmul 4 control = some 1116 := rfl
theorem control_cost : control.cost = 1116 := rfl
theorem control_valid : ValidMatmul4x4 control := by
  unfold ValidMatmul4x4
  rw [control_score, control_cost]

def initial : Mem := List.zip control.inputs (symbolicInputs 4)
def cut : Mem := ((runOps initial 0 (control.ops.take 1)).getD ([],0)).1
def suffix := control.ops.drop 1
def original : Poly := [([4],1)]
def key : Poly := [([8],1)]
def encoded : Poly := polyAdd original key
def perturbed := memSet cut 16 key

example : memGet initial 16 = some original := rfl
example : memGet cut 16 = some encoded := rfl
example : cut.any (fun cell => cell.2 == original) = false := rfl

def allReads (m : Mem) : List Inst → List (Nat × Option Poly)
  | [] => control.outputs.map (fun a => (a, memGet m a))
  | i :: rest =>
    let reads := (instSrcs i).map (fun a => (a, memGet m a))
    match stepInst m 0 i with
    | some (next, _) => reads ++ allReads next rest
    | none => reads

def expensiveReads (m : Mem) := (allReads m suffix).filter (25 < ·.1)
def finalOutput (m : Mem) (a : Nat) : Option Poly := do
  let (f, _) ← runOps m 0 suffix
  memGet f a

example : (expensiveReads cut).length = 13 := rfl
example : expensiveReads cut = expensiveReads perturbed := rfl
example : (allReads cut suffix).any (fun port => port.2 == some original) = false := rfl
example : ((allReads cut suffix).filter (fun port => port.2 == some encoded)).length = 5 := rfl
example : lastEntryRead control.ops control.outputs 16 = some 0 := rfl
example : lastEntryRead suffix control.outputs 16 = some 35 := rfl
example : finalOutput cut 19 ≠ finalOutput perturbed 19 := by decide

-- A genuine loss of cheap information has a different outcome.
example :
    ∃ a t, 25 < a ∧ lastEntryRead [.copy 1 26] [1] a = some t ∧
      memGet [(26,original)] a ≠ memGet [(26,key)] a := by
  apply differing_output_forces_high_entry_read [.copy 1 26] [1] 25
    (m := [(26,original)]) (n := [(26,key)]) (f := [(1,original),(26,original)])
    (g := [(1,key),(26,key)]) (c := 0) (d := 0) (cf := 6) (dg := 6)
    (out := 1) rfl rfl
  · intro a ha
    have h : a ≠ 26 := by omega
    simp [memGet, Ne.symm h]
  · simp
  · decide

#print axioms control_valid
#print axioms outputs_agree
#print axioms differing_output_forces_high_entry_read
#print axioms differing_output_forces_uncovered_entry_read
example : (((suffix.take 61).flatMap instSrcs).filter (25 < ·)).length = 0 := rfl
example : (allReads cut suffix)[102]? = some (5, some encoded) := rfl
example : suffix[60]? = some (.mul 5 5 13) := rfl
#print axioms entryRead_is_read
#print axioms lastEntryRead_spec
end RelayEncoding
