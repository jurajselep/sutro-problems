/-
  LOCKED VERIFICATION GATE:
  1. Checks exact theorem signatures of `UpperBound.matmul_4x4_upper_bound` and
     `LowerBound.matmul_4x4_lower_bound` against `Matmul4x4.Spec`.
  2. Checks `bestLBScore ≤ bestUBScore` (soundness sanity check: since `bestProgram` is valid,
     any sound lower bound automatically satisfies `LB ≤ UB`!).
  3. Collects all transitive axioms used by both theorems and FAILS compilation if ANY axiom
     outside `{propext, Classical.choice, Quot.sound}` is present (blocking `sorry`, custom `axiom`,
     `native_decide` / `Lean.ofReduceBool`, `Lean.trustCompiler`).
  4. Prints machine-readable JSON `{"lb": ..., "ub": ..., "gap": ..., "axioms_ok": true}`.
-/
import Lean
import Matmul4x4.Locked.Spec
import Matmul4x4.UpperBound
import Matmul4x4.LowerBound

namespace Matmul4x4.Locked.CheckGate

open Lean Meta Matmul4x4.Spec

-- Compile-time type & soundness checks:
theorem witness_ub : ∃ p : Program, ValidMatmul4x4 p ∧ p.cost ≤ Matmul4x4.UpperBound.bestUBScore :=
  Matmul4x4.UpperBound.matmul_4x4_upper_bound

theorem witness_lb : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ Matmul4x4.LowerBound.bestLBScore :=
  Matmul4x4.LowerBound.matmul_4x4_lower_bound

theorem lb_le_ub : Matmul4x4.LowerBound.bestLBScore ≤ Matmul4x4.UpperBound.bestUBScore := by
  obtain ⟨p, hp, hub⟩ := witness_ub
  exact Nat.le_trans (witness_lb p hp) hub

-- Calibrate Spec against 1x1 worked example (`1,2;mul 3,1,2;3` -> cost 5)
#guard scoreMatmul 1 { inputs := [1, 2], ops := [.mul 3 1 2], outputs := [3] } == some 5
-- Calibrate addrCost against exact boundary addresses 1..37:
#guard [1, 2, 4, 5, 9, 10, 16, 17, 25, 26, 36, 37].map addrCost == [1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7]
-- Deliberately broken 1x1 artifacts rejected by Spec:
#guard scoreMatmul 1 { inputs := [1, 2], ops := [.add 3 1 2], outputs := [3] } == none
#guard scoreMatmul 1 { inputs := [0, 2], ops := [.mul 3 0 2], outputs := [3] } == none
#guard scoreMatmul 1 { inputs := [1, 2], ops := [.mul 3 1 2, .mul 4 3 1], outputs := [4] } == none

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def verifyNoForbiddenAxioms (declName : Name) : MetaM (List Name) := do
  let axioms ← Lean.collectAxioms declName
  let mut bad : List Name := []
  for ax in axioms do
    if !(allowedAxioms.contains ax) then
      bad := ax :: bad
  if !bad.isEmpty then
    throwError s!"FORBIDDEN AXIOMS in {declName}: {bad}"
  return axioms.toList

#eval show MetaM Unit from do
  let ubAx ← verifyNoForbiddenAxioms ``Matmul4x4.UpperBound.matmul_4x4_upper_bound
  let lbAx ← verifyNoForbiddenAxioms ``Matmul4x4.LowerBound.matmul_4x4_lower_bound
  let lb := Matmul4x4.LowerBound.bestLBScore
  let ub := Matmul4x4.UpperBound.bestUBScore
  if lb > ub then
    throwError s!"SOUNDNESS VIOLATION: lb ({lb}) > ub ({ub})"
  IO.println s!"GATE_JSON: \{\"lb\": {lb}, \"ub\": {ub}, \"gap\": {ub - lb}, \"ub_axioms\": \"{ubAx}\", \"lb_axioms\": \"{lbAx}\", \"axioms_ok\": true}"

end Matmul4x4.Locked.CheckGate
