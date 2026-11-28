import Matmul4x4.Proofs.MixedSupply
import Matmul4x4.Proofs.ResidentCut

namespace Matmul4x4.Proofs.RoundedSupply

open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse
open Classical

/-- Five copies of the raw mixed cover and one of small-product visibility
cancel the clean-direction count. The division rounds the supply floor up. -/
theorem round_budget (P D supply clean mixed : Nat)
    (raw : 32 + 2 * D + mixed ≤ clean + 2 * supply)
    (visible : 485 + 5 * clean ≤ 4 * D + 8 * P) :
    (645 + 6 * D + 5 * mixed - 8 * P + 9) / 10 ≤ supply := by
  omega

theorem program_budget (S : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let mem := p.inputs.zip (symbolicInputs 4)
    let ws := collectEssMulWedgesExact mem p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let T := (645 + 6 * D + 5 * MixedSupply.mixed mem p.ops - 8 * ws.length + 9) / 10
    ws.length ≤ 38 →
    T ≤ S + traceMulQZero S mem p.ops + traceNonMulQZero 0 mem p.ops +
      cancellationReads mem p.ops := by
  intro mem ws D T small
  obtain ⟨clean, _, visibility, _, raw⟩ := MixedSupply.program_budget S p hv
  have v := visibility (Or.inl small)
  dsimp only [mem, ws, D, T] at *
  exact round_budget _ _ _ clean _ (by omega) v

/-- At tiers at most 16, the pure nonmultiplication floor and the exit-or-spill
floor leave only the rest of the tier budget for multiplication operands. -/
theorem projected_budget (S : Nat) (hS : 1 ≤ S ∧ S ≤ 16)
    (p : Program) (hv : ValidMatmul4x4 p) :
    let mem := p.inputs.zip (symbolicInputs 4)
    let ws := collectEssMulWedgesExact mem p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let T := (645 + 6 * D + 5 * MixedSupply.mixed mem p.ops - 8 * ws.length + 9) / 10
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1=e ∨ w.2=e))).length) ∧
      (ws.length ≤ 38 →
        T + 49 ≤ 3*S + opsReadsAbove S p + exitReadsAbove S p + freq.length +
          traceNonMulQZero 0 mem p.ops + cancellationReads mem p.ops) := by
  intro mem ws D T
  obtain ⟨hin, pos, nd, _, _, hr, hc⟩ := unpack_valid p hv
  obtain ⟨freq, fn, touch, hf⟩ := UntouchedRank.missed_directions_exact p hin pos nd hr hc
  refine ⟨freq, fn, hf, ?_⟩
  intro small
  have h := program_budget S p hv small
  have ha := touch S
  have hb := ResidentCut.exit_or_spill_at S hS p hr hc
  have split := opsReadsAbove_eq_two_split S p.ops hr
  have pureSplit := traceQZero_eq_nonMul_add_mul S p.ops mem
  dsimp only [mem, ws, D, T] at *
  unfold opsReadsAbove at h split ⊢
  omega

/-- At the 25-cell tier the split uses nonnegativity of quadratic and exit reads. -/
theorem projected_budget25 (p : Program) (hv : ValidMatmul4x4 p) :
    let mem := p.inputs.zip (symbolicInputs 4)
    let ws := collectEssMulWedgesExact mem p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let T := (645 + 6 * D + 5 * MixedSupply.mixed mem p.ops - 8 * ws.length + 9) / 10
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1=e ∨ w.2=e))).length) ∧
      (ws.length ≤ 38 →
        T ≤ 18 + opsReadsAbove 25 p + exitReadsAbove 25 p + freq.length +
          traceNonMulQZero 0 mem p.ops + cancellationReads mem p.ops) := by
  intro mem ws D T
  obtain ⟨hin, pos, nd, _, _, hr, hc⟩ := unpack_valid p hv
  obtain ⟨freq, fn, touch, hf⟩ := UntouchedRank.missed_directions_exact p hin pos nd hr hc
  refine ⟨freq, fn, hf, ?_⟩
  intro small
  have h := program_budget 25 p hv small
  have ha := touch 25
  have split := opsReadsAbove_eq_two_split 25 p.ops hr
  have pureSplit := traceQZero_eq_nonMul_add_mul 25 p.ops mem
  dsimp only [mem, ws, D, T] at *
  unfold opsReadsAbove at split ⊢
  omega

#print axioms projected_budget
#print axioms projected_budget25

end Matmul4x4.Proofs.RoundedSupply

namespace Matmul4x4.Proofs.RoundedSupply

/-- In the 38-product profile at these projected counters, the tier-nine
operand budget is exact and the mixed injection count is zero. -/
theorem tier9_at_38 (N M Q E clean mixed : Nat)
    (touch : 23 ≤ N) (exitSpill : 8 ≤ Q + E)
    (total : N + M + Q + E = 37)
    (raw : 32 + 2 * 46 + mixed ≤ clean + 2 * (9 + M + 47))
    (visible : 485 + 5 * clean ≤ 4 * 46 + 8 * 38) :
    N = 23 ∧ M = 6 ∧ Q + E = 8 ∧ clean = 0 ∧ mixed = 0 := by
  have h := round_budget 38 46 (9 + M + 47) clean mixed raw visible
  omega

#print axioms tier9_at_38

end Matmul4x4.Proofs.RoundedSupply
