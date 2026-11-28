"""Emit a kernel-checkable audit for the saved permanent encoding."""
import sys
from eviction import ROOT, addr, score_4x4

mode = sys.argv[1] if len(sys.argv) > 1 else "permanent"
name, cheap, partner, encoded_reads, last_entry, changed_output = {
    "permanent": ("PermanentEncoding", 13, 22, 4, 105, 5),
    "relay": ("RelayEncoding", 16, 19, 5, 35, 19),
    "clean_relay": ("CleanRelayEncoding", 16, 2, 5, 21, 19),
}[mode]
path = ROOT / f"work/{mode}.ir"
ir = path.read_text()
lines = ir.splitlines()
inputs = addr(lines[0])
outputs = addr(lines[-1])
ops = ",\n    ".join("." + line.split()[0] + " " + " ".join(map(str, addr(line)))
                     for line in lines[1:-1])
source = f"""import Matmul4x4.Proofs.LastEntryRead
open Matmul4x4.Spec Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.LastEntryRead

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace {name}

def control : Program := {{
  inputs := {inputs}
  ops := [
    {ops}
  ]
  outputs := {outputs}
}}

theorem control_score : scoreMatmul 4 control = some {score_4x4(ir)} := rfl
theorem control_cost : control.cost = {score_4x4(ir)} := rfl
theorem control_valid : ValidMatmul4x4 control := by
  unfold ValidMatmul4x4
  rw [control_score, control_cost]

"""
source += """def initial : Mem := List.zip control.inputs (symbolicInputs 4)
def cut : Mem := ((runOps initial 0 (control.ops.take 1)).getD ([],0)).1
def suffix := control.ops.drop 1
def original : Poly := [([{originalIndex}],1)]
def key : Poly := [([{keyIndex}],1)]
def encoded : Poly := polyAdd original key
def perturbed := memSet cut {cheap} key

example : memGet initial {cheap} = some original := rfl
example : memGet cut {cheap} = some encoded := rfl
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
example : ((allReads cut suffix).filter (fun port => port.2 == some encoded)).length = {encodedReads} := rfl
example : lastEntryRead control.ops control.outputs {cheap} = some 0 := rfl
example : lastEntryRead suffix control.outputs {cheap} = some {lastEntry} := rfl
example : (finalOutput perturbed {changedOutput}).isSome = true := rfl
example : finalOutput cut {changedOutput} ≠ finalOutput perturbed {changedOutput} := by decide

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
"""
for marker, value in {
    "originalIndex": inputs.index(cheap),
    "keyIndex": inputs.index(partner),
    "cheap": cheap,
    "encodedReads": encoded_reads,
    "lastEntry": last_entry,
    "changedOutput": changed_output,
}.items():
    source = source.replace("{" + marker + "}", str(value))
if mode == "relay":
    source += """example : (((suffix.take 61).flatMap instSrcs).filter (25 < ·)).length = 0 := rfl
example : (allReads cut suffix)[102]? = some (5, some encoded) := rfl
example : suffix[60]? = some (.mul 5 5 13) := rfl
"""
if mode == "clean_relay":
    source += """example : (((suffix.take 75).flatMap instSrcs).filter (25 < ·)).length = 0 := rfl
example : (allReads cut suffix)[88]? = some (5, some encoded) := rfl
example : suffix[46]? = some (.mul 5 5 13) := rfl
example : suffix[75]? = some (.copy 19 38) := rfl
example : lastEntryRead (suffix.drop 22) control.outputs 5 = some 24 := rfl
"""
source += """#print axioms entryRead_is_read
#print axioms lastEntryRead_spec
"""
source += f"end {name}\n"
(ROOT / f"work/{name}.lean").write_text(source)
