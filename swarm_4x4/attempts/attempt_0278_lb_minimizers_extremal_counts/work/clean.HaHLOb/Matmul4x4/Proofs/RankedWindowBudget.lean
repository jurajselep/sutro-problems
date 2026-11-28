import Matmul4x4.Proofs.ProductWindowSpill
import Matmul4x4.Proofs.SharedRankSlack
import Matmul4x4.Proofs.CleanBasis

namespace Matmul4x4.Proofs.RankedWindowBudget

open Matmul4x4.Spec Algebra SpaceTime FourUse TierDecomp CheapScan CopyCharge Pigeonhole
open ProductWindowSpill

/-- The high-rank read forced by a full tier cannot pay for an essential
product spill. The Hall token and read counts all come from this program. -/
theorem full_tier_window_budget (S : Nat) (tier : 1 ≤ S ∧ S ≤ 16)
    (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove S p = 16 - S) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let q := traceCount isQNonZero S m p.ops
    ∀ (xs : List LinVec) (count : Nat), q ≤ 2 → xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      ProductWindows S p.outputs [] m 0 p.ops count →
      2 * (xs.length + count + 1) + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
          cancellationReads m p.ops + q) := by
  intro m q xs count hq hnd hxs hw
  have hhigh := ResidentCut.full_tier_has_high_read S tier p hv he hq
  have hsplit := trace_rank_split S m p.ops
  have hbudget := valid_program_window_budget S p hv xs count hnd hxs hw
  dsimp only [m, q] at *
  omega

/-- The same charge holds for overlapping windows at zero Hall slack. -/
theorem full_tier_saturated_budget (S : Nat) (tier : 1 ≤ S ∧ S ≤ 16)
    (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove S p = 16 - S) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let q := traceCount isQNonZero S m p.ops
    ∀ (xs : List LinVec), q ≤ 2 → xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
        cancellationReads m p.ops) ≤ 2 * xs.length + traceAddSubQZero m p.ops →
      pressuredProducts S [] m p.ops p.outputs + 1 ≤ q := by
  intro m q xs hq hnd hxs hsat
  have hhigh := ResidentCut.full_tier_has_high_read S tier p hv he hq
  have hsplit := trace_rank_split S m p.ops
  have hbudget := valid_program_saturated_budget S p hv xs hnd hxs hsat
  dsimp only [m, q] at *
  omega

open CharacterRows CharacterIntersection TaggedAdjacency

/-- The exact collector in the window ledger is also the ordered edge list
of the simple tagged graph in the tight 38-by-46 family. -/
theorem tight_graph_window_budget (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let q := traceCount isQNonZero 4 m p.ops
    ∀ (xs : List LinVec), xs.length = 46 → ws.length = 38 → xs.Nodup →
      (∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) →
      (∀ x ∈ xs, ∃ w ∈ ws, x = w.1 ∨ x = w.2) →
      q ≤ 2 →
      ∃ rows : List Row,
        rows.map (fun r => (r.u, r.v)) = ws ∧
        (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
        (∀ r ∈ rows, r.tag ≠ 0) ∧ rows.Pairwise (fun a b => ¬ SharedRankSlack.samePair a b) ∧
        ∀ n, ProductWindows 4 p.outputs [] m 0 p.ops n →
          2 * (47 + n) + traceAddSubQZero m p.ops ≤
            2 * (4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
              cancellationReads m p.ops + q) := by
  intro m ws q xs hx hp hnd hcover hused hq
  obtain ⟨rows, hpairs, hselected, htags, hsimple⟩ :=
    SharedRankSlack.program_simple_nonzero_38_46 p hv xs hx hp hcover
  refine ⟨rows, hpairs, hselected, htags, hsimple, ?_⟩
  intro n hw
  have h := full_tier_window_budget 4 (by decide) p hv he xs n hq hnd hused hw
  dsimp only [m, q] at *
  omega

/-- At the tight whole-token budget, the exact graph's clean-basis
constraint rules out returns. Any slow product write must compete only for
the low-rank remainder of the quadratic read budget. -/
theorem tight_graph_tier_budget (S : Nat) (tier : 1 ≤ S ∧ S ≤ 16)
    (p : Program) (hv : ValidMatmul4x4 p) (he : exitReadsAbove S p = 16 - S) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ (xs : List LinVec), xs.length = 46 → ws.length = 38 → xs.Nodup →
      (∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) →
      (∀ x ∈ xs, ∃ w ∈ ws, x = w.1 ∨ x = w.2) →
      S + traceMulQZero S m p.ops ≤ 15 → traceNonMulQZero 0 m p.ops = 47 →
      cancellationReads m p.ops = 0 →
      traceCount isQNonZero S m p.ops ≤ 2 →
      operandReturns S [] m p.ops = 0 ∧
      pressuredProducts S [] m p.ops p.outputs ≤ spilledProducts S m p.ops p.outputs ∧
      spilledProducts S m p.ops p.outputs + 1 ≤ traceCount isQNonZero S m p.ops := by
  intro m ws xs hx hp hnd hcover hused hm hn hd hq
  obtain ⟨hlen, _, _, f, cf, hrun, hcol⟩ := unpack_valid p hv
  obtain ⟨d, hadd, hclean⟩ := CleanBasis.cover p hlen hrun hcol xs hcover
  change 480 + 5 * d ≤ 4 * xs.length + 8 * ws.length at hclean
  have hadd' : 31 ≤ traceAddSubQZero m p.ops := by
    change 32 ≤ d + traceAddSubQZero m p.ops at hadd
    omega
  obtain ⟨cover, hcov, hcost⟩ := hall_cover_returns S p hrun
  have hlenCover := hnd.length_le_of_subset (l₂ := cover) (by
    intro x hx
    obtain ⟨w,hw,hxw⟩ := hused x hx
    rcases hxw with rfl | rfl
    · exact (hcov w hw).1
    · exact (hcov w hw).2)
  change 2 * (cover.length + operandReturns S [] m p.ops) + traceAddSubQZero m p.ops ≤
    2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) at hcost
  have hz : operandReturns S [] m p.ops = 0 := by omega
  have hpress := pressuredProducts_le_spills S p.ops [] m p.outputs hz
  have hspills := program_spills_le_reads S p hv
  have hhigh := ResidentCut.full_tier_has_high_read S tier p hv he hq
  have hsplit := trace_rank_split S m p.ops
  dsimp only [m] at *
  exact ⟨hz, hpress, by omega⟩

/-- The 38-product row's tier-nine budget is spent by the same clean basis.
Every essential product writes at address at most nine. At most one writes
above four, so a spilled essential product can only use addresses 5–9. -/
theorem tight_graph_nested_spills (p : Program) (hv : ValidMatmul4x4 p)
    (he4 : exitReadsAbove 4 p = 12) (hr9 : opsReadsAbove 9 p + exitReadsAbove 9 p = 37) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ (xs : List LinVec), xs.length = 46 → ws.length = 38 → xs.Nodup →
      (∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) →
      (∀ x ∈ xs, ∃ w ∈ ws, x = w.1 ∨ x = w.2) →
      traceNonMulQZero 0 m p.ops = 47 → cancellationReads m p.ops = 0 →
      traceMulQZero 4 m p.ops = 11 → traceCount isQNonZero 4 m p.ops ≤ 2 →
      23 ≤ traceNonMulQZero 9 m p.ops →
      spilledProducts 4 m p.ops p.outputs ≤ 1 ∧
      operandReturns 9 [] m p.ops = 0 ∧ spilledProducts 9 m p.ops p.outputs = 0 := by
  intro m ws xs hx hp hnd hcover hused hn hd hm4 hq4 hn9
  obtain ⟨hlen, _, _, f, cf, hrun, hcol⟩ := unpack_valid p hv
  obtain ⟨d, hadd, hclean⟩ := CleanBasis.cover p hlen hrun hcol xs hcover
  change 480 + 5 * d ≤ 4 * xs.length + 8 * ws.length at hclean
  change 32 ≤ d + traceAddSubQZero m p.ops at hadd
  obtain ⟨cover, hcov, hcost⟩ := hall_cover_returns 9 p hrun
  have hlenCover := hnd.length_le_of_subset (l₂ := cover) (by
    intro x hx
    obtain ⟨w,hw,hxw⟩ := hused x hx
    rcases hxw with rfl | rfl
    · exact (hcov w hw).1
    · exact (hcov w hw).2)
  change 2 * (cover.length + operandReturns 9 [] m p.ops) + traceAddSubQZero m p.ops ≤
    2 * (9 + traceMulQZero 9 m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) at hcost
  have hsplit := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hlinear := traceQZero_eq_nonMul_add_mul 9 p.ops m
  have hexit := ResidentCut.exit_or_spill_at 9 (by decide) p hrun hcol
  obtain ⟨hout,hpos,hndout⟩ := noDup_outputs_of_valid hcol
  have hexitMin := countGt_ge_sub 9 p.outputs hpos hndout
  change _ ≤ countGt 9 p.outputs at hexitMin
  rw [hout] at hexitMin
  change 7 ≤ exitReadsAbove 9 p at hexitMin
  have hm9 : traceMulQZero 9 m p.ops = 6 := by
    unfold opsReadsAbove at hr9
    dsimp only [m] at *
    omega
  have hret9 : operandReturns 9 [] m p.ops = 0 := by omega
  have hq9 : traceCount isQNonZero 9 m p.ops + exitReadsAbove 9 p = 8 := by
    unfold opsReadsAbove at hr9
    dsimp only [m] at *
    omega
  have hfour := (tight_graph_tier_budget 4 (by decide) p hv he4 xs hx hp hnd hcover hused (by dsimp only [m] at hm4; omega) hn hd
    hq4).2.2
  refine ⟨by dsimp only [m] at *; omega, hret9, ?_⟩
  by_cases h : traceCount isQNonZero 9 m p.ops = 0
  · have hsplit9 := trace_rank_split 9 m p.ops
    have hspills := program_spills_le_reads 9 p hv
    dsimp only [m] at *
    omega
  · have he9 : exitReadsAbove 9 p = 7 := by
      dsimp only [m] at h hq9
      omega
    have hbudget := (tight_graph_tier_budget 9 (by decide) p hv he9 xs hx hp hnd hcover hused (by dsimp only [m] at hm9; omega) hn hd
      (by dsimp only [m] at hq9; omega)).2.2
    dsimp only [m] at *
    omega

end Matmul4x4.Proofs.RankedWindowBudget
