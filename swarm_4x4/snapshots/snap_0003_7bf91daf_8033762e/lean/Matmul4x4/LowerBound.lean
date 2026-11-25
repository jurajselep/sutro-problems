import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.ExitAndInputs

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.ExitAndInputs

/-- Current best Lean-verified unconditional lower bound on 4x4 matmul cost:
    137 (32 distinct essential input first-reads) + 50 (16 distinct exit reads) = 187. -/
def bestLBScore : Nat := 187

theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore := by
  intro p hv
  unfold ValidMatmul4x4 scoreMatmul at hv
  have ⟨osim, hsim⟩ : ∃ osim, simulate p (symbolicInputs 4) = osim := ⟨_, rfl⟩
  rw [hsim] at hv
  cases osim with
  | none => cases hv
  | some simRes =>
    cases simRes with
    | mk actual simCost =>
      dsimp only at hv
      have ⟨beq0, heq_b⟩ : ∃ beq0, (actual == expectedMatmulOutputs 4) = beq0 := ⟨_, rfl⟩
      rw [heq_b] at hv
      cases beq0 with
      | false => cases hv
      | true =>
        have hact : actual = expectedMatmulOutputs 4 := LawfulBEq.eq_of_beq heq_b
        unfold simulate at hsim
        have ⟨c1, hc1⟩ : ∃ c1, (p.inputs.length != (symbolicInputs 4).length) = c1 := ⟨_, rfl⟩
        rw [hc1] at hsim
        cases c1 with
        | true => cases hsim
        | false =>
          have ⟨c2, hc2⟩ : ∃ c2, (!(p.inputs.all (· ≥ 1))) = c2 := ⟨_, rfl⟩
          rw [hc2] at hsim
          cases c2 with
          | true => cases hsim
          | false =>
            have ⟨c3, hc3⟩ : ∃ c3, (!(allDistinct p.inputs)) = c3 := ⟨_, rfl⟩
            rw [hc3] at hsim
            cases c3 with
            | true => cases hsim
            | false =>
              change (match runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops with
                | none => none
                | some (finalMem, opsCost) => collectOutputs finalMem opsCost p.outputs) =
                some (actual, simCost) at hsim
              have ⟨orun, hrun⟩ :
                  ∃ orun, runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = orun := ⟨_, rfl⟩
              rw [hrun] at hsim
              cases orun with
              | none => cases hsim
              | some runRes =>
                cases runRes with
                | mk finalMem opsCost =>
                  change collectOutputs finalMem opsCost p.outputs = some (actual, simCost) at hsim
                  rw [hact] at hsim
                  have hops :=
                    ops_cost_ge_137 p.inputs p.ops p.outputs _ _ _ hrun hsim
                  have hexit := exit_cost_ge_50 _ p.outputs _ _ hsim
                  unfold Program.cost bestLBScore
                  omega

end Matmul4x4.LowerBound
