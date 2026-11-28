import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.NearTierCovers
import Matmul4x4.Proofs.FinalSupport

namespace Matmul4x4.Proofs.PermanentOutputCuts
open Matmul4x4.Spec Algebra SpaceTime CheapScan TierDecomp Pigeonhole
open Classical

private theorem boundary_of_run {mem final : Mem} {cost total : Nat} {ops : List Inst}
    (run : runOps mem cost ops = some (final, total)) :
    boundaryAt mem ops ops.length = some final := by
  induction ops generalizing mem cost with
  | nil =>
    simp [runOps] at run
    simp [boundaryAt, run.1]
  | cons inst rest ih =>
    cases step : stepInst mem cost inst with
    | none => simp [runOps, step] at run
    | some state =>
      obtain ⟨next, nextCost⟩ := state
      obtain ⟨zeroCost, zeroStep⟩ := stepInst_zero_of_some step
      simp only [runOps, step] at run
      simpa [boundaryAt, zeroStep] using ih run

private theorem boundary_append (head tail : List Inst) {mem mid : Mem}
    (pref : boundaryAt mem head head.length = some mid) :
    boundaryAt mem (head ++ tail) head.length = some mid := by
  induction head generalizing mem with
  | nil => simpa [boundaryAt] using pref
  | cons inst rest ih =>
    cases step : stepInst mem 0 inst with
    | none => simp [boundaryAt, step] at pref
    | some state =>
      obtain ⟨next, cost⟩ := state
      simp [boundaryAt, step] at pref ⊢
      exact ih pref

private theorem untouched {mem final : Mem} {cost total addr : Nat} {ops : List Inst}
    (run : runOps mem cost ops = some (final, total))
    (keep : addr ∉ ops.map instDst) : memGet mem addr = memGet final addr := by
  induction ops generalizing mem cost with
  | nil =>
    simp [runOps] at run
    rw [run.1]
  | cons inst rest ih =>
    cases step : stepInst mem cost inst with
    | none => simp [runOps, step] at run
    | some state =>
      obtain ⟨next, nextCost⟩ := state
      simp only [runOps, step] at run
      have ne : addr ≠ instDst inst := fun eq => keep (by simp [eq])
      exact (stepInst_other_eq step ne).symm.trans (ih run fun h => keep (by simp [h]))

/-- A cheap exit whose last write is before the cut occupies a cell that holds
no linear multiplication operand. The memory is exactly the Hall cut memory. -/
theorem blocked_of_permanent_outputs (p : Program) (valid : ValidMatmul4x4 p)
    (S : Nat) (cut : OperandCut) (distinct : cut.occupied.Nodup)
    (permanent : ∀ addr ∈ cut.occupied,
      (0 < addr ∧ addr ≤ S) ∧ addr ∈ p.outputs ∧
        addr ∉ (p.ops.drop cut.time).map instDst)
    (within : cut.time ≤ p.ops.length) :
    cut.blocked S (p.inputs.zip (symbolicInputs 4)) p.ops := by
  obtain ⟨_, _, _, final, cost, run, outputs⟩ := unpack_valid p valid
  let head := p.ops.take cut.time
  let tail := p.ops.drop cut.time
  have split : head ++ tail = p.ops := List.take_append_drop ..
  have len : head.length = cut.time := by simp [head, Nat.min_eq_left within]
  rw [← split] at run
  obtain ⟨mid, midCost, first, last⟩ := LoomisWhitney.runOps_append head tail run
  have cutMem := boundary_append head tail (boundary_of_run first)
  rw [split, len] at cutMem
  refine ⟨distinct, ?_⟩
  intro addr member
  obtain ⟨cheap, exit, unchanged⟩ := permanent addr member
  refine ⟨cheap, ?_⟩
  intro v value zero
  rw [cutMem] at value
  change memGet mid addr = some v at value
  obtain ⟨outLen, _, outGet⟩ := collectOutputs_props p.outputs outputs
  obtain ⟨i, hi, addrEq⟩ := exists_nthDef_of_mem 0 p.outputs exit
  have i16 : i < 16 := by simpa [outLen, expectedMatmulOutputs4_len] using hi
  have finalValue := outGet i hi
  rw [addrEq, ← untouched last unchanged, value] at finalValue
  have form := FinalSupport.output_form ⟨i, i16⟩
  change qOfPoly (nthDef [] (expectedMatmulOutputs 4) i) = cOutIdx ⟨i, i16⟩ at form
  have outEq := Option.some.inj finalValue
  rw [← outEq] at form
  unfold isQZero at zero
  rw [zero] at form
  exact (cOutIdx_not_imDimLe_7 ⟨i, i16⟩
    (form ▸ imDimLe_mono (by decide) imDimLe_zero)).elim

/-- Charge crossing operand gaps after reserving the cheap cells already
committed to outputs on the same execution. -/
theorem interval_hall_with_permanent_outputs
    (S : Nat) (p : Program) (valid : ValidMatmul4x4 p) (cuts : List OperandCut) :
    let mem := p.inputs.zip (symbolicInputs 4)
    let wedges := FourUse.collectEssMulWedgesExact mem p.ops p.outputs
    (∀ cut ∈ cuts, (cut.required ++ cut.gaps.map OperandGap.direction).Nodup) →
    (∀ cut ∈ cuts, ∀ x ∈ cut.required, availableAt S mem p.ops cut.time x) →
    (∀ cut ∈ cuts, cut.time ≤ p.ops.length ∧ cut.occupied.Nodup ∧
      ∀ addr ∈ cut.occupied, (0 < addr ∧ addr ≤ S) ∧ addr ∈ p.outputs ∧
        addr ∉ (p.ops.drop cut.time).map instDst) →
    (∀ cut ∈ cuts, ∀ gap ∈ cut.gaps,
      gap.firstUse < cut.time ∧ cut.time < gap.nextUse ∧
      availableAt S mem p.ops gap.firstUse gap.direction ∧
      availableAt S mem p.ops gap.nextUse gap.direction) →
    (cuts.flatMap OperandCut.entries).Pairwise (fun a b => SeparateGaps a.1 b.1) →
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (wedges.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      32 + 2 * NearTierCovers.incidence freq.length wedges.length +
        2 * (cuts.map (OperandCut.deficit S)).sum ≤
          freq.length + 2 * (S + FourUse.traceMulQZero S mem p.ops +
            FourUse.traceNonMulQZero 0 mem p.ops + FourUse.cancellationReads mem p.ops) +
              4 * wedges.length := by
  intro mem wedges distinct required permanent ends separate freq nodup frequency
  exact NearTierCovers.interval_hall_budget S p valid cuts distinct required
    (fun cut h => blocked_of_permanent_outputs p valid S cut
      (permanent cut h).2.1 (permanent cut h).2.2 (permanent cut h).1)
    ends separate freq nodup frequency

end Matmul4x4.Proofs.PermanentOutputCuts
