import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.CopyCharge

open Matmul4x4.Spec Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

def isAddSub : Inst → Bool
  | .add _ _ _ | .sub _ _ _ => true
  | _ => false

/-- Count quadratic-zero operand reads at positive addresses in ADD and SUB instructions. -/
noncomputable def traceAddSubQZero : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (if isAddSub inst then readPredCount isQZero 0 mem (instSrcs inst) else 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceAddSubQZero mem' rest
    | none => 0

end Matmul4x4.Proofs.CopyCharge
