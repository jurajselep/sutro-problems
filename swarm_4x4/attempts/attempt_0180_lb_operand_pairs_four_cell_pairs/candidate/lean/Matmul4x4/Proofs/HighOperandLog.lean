import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.HighOperandLog
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- The high-address operand log retains individual source occurrences. -/
noncomputable def highReadDirections (S : Nat) (m : Mem) (srcs : List Nat) : List LinVec :=
  srcs.filterMap (fun a => (memGet m a).bind fun v =>
    if S < a ∧ isQZero v then some (lOfPoly v) else none)

theorem mem_highReadDirections {S a : Nat} {m : Mem} {srcs : List Nat} {v : Poly}
    (ha : a ∈ srcs) (hm : memGet m a = some v) (hS : S < a) (hz : isQZero v) :
    lOfPoly v ∈ highReadDirections S m srcs :=
  List.mem_filterMap.mpr ⟨a, ha, by simp [hm, hS, hz]⟩

theorem length_highReadDirections (S : Nat) (m : Mem) (srcs : List Nat) :
    (highReadDirections S m srcs).length = readPredCount isQZero S m srcs := by
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    cases hm : memGet m a with
    | none => simpa [highReadDirections, readPredCount, sumList_cons, hm] using ih
    | some v =>
      by_cases h : S < a ∧ isQZero v <;>
        simp [highReadDirections, readPredCount, sumList_cons, hm, h, b2n] at ih ⊢ <;> omega

noncomputable def highMulDirections (S : Nat) : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest =>
    (if isMulInst i then highReadDirections S m (instSrcs i) else []) ++
      match stepInst m 0 i with
      | some (next, _) => highMulDirections S next rest
      | none => []

theorem length_highMulDirections (S : Nat) (m : Mem) (ops : List Inst) :
    (highMulDirections S m ops).length = traceMulQZero S m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [highMulDirections, traceMulQZero, List.length_append]
    congr 1
    · split <;> simp [length_highReadDirections]
    · split <;> rename_i he <;> simp [he, ih]

end Matmul4x4.Proofs.HighOperandLog
