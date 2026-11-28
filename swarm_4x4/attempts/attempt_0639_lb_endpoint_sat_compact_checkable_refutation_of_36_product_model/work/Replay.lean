import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Lean.Meta.Tactic.BVDecide.LRAT.Trim
open Std.Sat
open Std.Tactic.BVDecide

def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let mut clauses := #[]
  for line in (← IO.FS.lines path) do
    if line.startsWith "c" || line.startsWith "p" || line.isEmpty then continue
    let mut clause : CNF.Clause Nat := .empty
    for lit in (line.splitOn " ").filter (· != "") do
      let some n := lit.toInt? | throw (IO.userError "malformed literal")
      if n==0 then break
      clause := clause.add (n.natAbs-1) (decide (0<n))
    clauses := clauses.push clause
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  let [cnf, cert, trimmed] := args | throw (IO.userError "expected cnf, certificate, trimmed output")
  let input ← readCNF cnf
  let original ← LRAT.loadLRATProof cert
  let start ← IO.monoMsNow
  let .ok proof := Lean.Meta.Tactic.BVDecide.LRAT.trim original | throw (IO.userError "trim failed")
  LRAT.dumpLRATProof trimmed proof true
  let checkStart ← IO.monoMsNow
  let ok := LRAT.check proof input
  IO.println s!"clauses={input.clauses.size} original_actions={original.size} trimmed_actions={proof.size} check={ok} trim_and_write_ms={checkStart-start} check_ms={(← IO.monoMsNow)-checkStart}"
  return if ok then 0 else 1
