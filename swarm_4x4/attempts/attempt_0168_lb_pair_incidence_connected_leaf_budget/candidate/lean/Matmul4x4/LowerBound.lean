import Matmul4x4.Proofs.ConnectedLeafBudget
import Matmul4x4.Proofs.StrictCounts
import Matmul4x4.Proofs.StrictTierCovers
import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.TwoFinalCuts
import Matmul4x4.Proofs.QuadraticReserve
import Matmul4x4.Proofs.FirstSpill
import Matmul4x4.Proofs.CleanBasis
import Matmul4x4.Proofs.OperandMixing
import Matmul4x4.Proofs.ResidentCut
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.CheapForms

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

/-- Essential products, their eventual low-rank reads, the four- and nine-cell operand covers, and the first spill above address 25 jointly bound read cost. -/
def bestLBScore : Nat := 445

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore := by
  obtain ⟨hlen_in, hpos_in, hnd_in, finalMem, opsCost, hrun, hcol⟩ := unpack_valid p hv
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hops_pos := runOps_srcs_pos p.ops hrun
  obtain ⟨hlen_out_nd, hout_pos, hnd_out⟩ := noDup_outputs_of_valid hcol
  have htier := cost_ge_tier_sum p hops_pos hout_pos
  have hexit0 : exitReadsAbove 0 p ≥ 16 := by
    have h := countGt_ge_sub 0 p.outputs hout_pos hnd_out
    unfold exitReadsAbove; omega
  have hexit1 : exitReadsAbove 1 p ≥ 15 := by
    have h := countGt_ge_sub 1 p.outputs hout_pos hnd_out
    unfold exitReadsAbove; omega
  have hexit4 : exitReadsAbove 4 p ≥ 12 := by
    have h := countGt_ge_sub 4 p.outputs hout_pos hnd_out
    unfold exitReadsAbove; omega
  have hcw9 := Matmul4x4.Proofs.CutwidthM1.cutwidth_tier9_ge_34 p hlen_in hnd_in hrun hcol
  have hcw16 := Matmul4x4.Proofs.CutwidthM1.cutwidth_tier16_ge_20 p hlen_in hnd_in hrun hcol
  have hsplit0 := opsReadsAbove_0_eq_three_split p.ops hrun
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops hrun
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops hrun
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hspill25 : 10 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p :=
    RankLossResult.rank_loss_reads p hv 25
  have hvd0 : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hseen0 : ∀ a v, memGet initMem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ ([] : List QuadForm) :=
    fun a v hm hh3 => False.elim (hh3 (by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact imDimLe_mono (show 0 ≤ 2 by omega) imDimLe_zero))
  obtain ⟨hvlog, hfin_seen, hqnz1_ge, hhi0_ge⟩ :=
    buildCreations_props p.ops initMem finalMem 0 opsCost [] hrun hvd0 hseen0
  have hlow0_ge := Matmul4x4.Proofs.CreationCluster.buildCreations_lowCost_bound
    p.ops initMem finalMem 0 opsCost [] hrun hvd0 hseen0
  simp only [List.nil_append] at hfin_seen
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hcout_in_recs : ∀ q ∈ cOutList, q ∈ (buildCreations initMem [] p.ops).map CreationRec.q := by
    intro q hq
    simp only [cOutList, List.mem_map] at hq
    obtain ⟨idx, _, rfl⟩ := hq
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    have hh3 : isH3 (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) := by
      intro hd2; rw [hq_eq] at hd2
      exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 2 ≤ 7 by omega) hd2)
    rw [← hq_eq]
    exact hfin_seen _ _ hm hh3
  obtain ⟨hrecs_32, hcost_2n⟩ :=
    Matmul4x4.Proofs.CreationCluster.creation_cluster_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs
  obtain ⟨frequent, hnd, htouched, hfreq⟩ :=
    UntouchedRank.missed_directions_exact p hlen_in hpos_in hnd_in hrun hcol
  let prod := (collectEssMulWedgesExact initMem p.ops p.outputs).length
  have hsub := (ExactProducts.sublist p.ops initMem p.outputs).length_le
  obtain ⟨pairCover, hpairCover, hpairCost⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  have hpairInc := FreshForms.frequent_operand_cover _ pairCover frequent
    (ExactProducts.spans_outputs p hrun hcol) hpairCover hnd hfreq
  have hreserve := joint_quadratic_reads_reserved p hrun hcol
  have hapaired : 528 + 5 * frequent.length ≤
      4 * (traceNonMulQZero 1 initMem p.ops + traceMulQZero 4 initMem p.ops +
        traceCount isQNonZero 1 initMem p.ops) + 6 * prod := by
    dsimp only [prod, initMem] at hpairCost hpairInc hreserve ⊢
    omega
  have hspill := ResidentCut.exit_or_spill p hrun hcol
  have hoverlap := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  -- The nine-cell tier has at least 23 − c nonmultiplication reads and
  -- seven exit reads, leaving only its remaining budget for product operands.
  have hspill9 := ResidentCut.exit_or_spill_at 9 (by decide) p hrun hcol
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hqz_sp9 := traceQZero_eq_nonMul_add_mul 9 p.ops initMem
  have hbudget9 : 31 + traceMulQZero 9 initMem p.ops ≤
      frequent.length + (opsReadsAbove 9 p + exitReadsAbove 9 p) := by
    have htouch9 := htouched 9
    unfold opsReadsAbove
    dsimp only [initMem] at *
    omega
  let r₉ := opsReadsAbove 9 p + exitReadsAbove 9 p
  let cancels := cancellationReads initMem p.ops
  have hreserve0 := QuadraticReserve.reserve p hrun hcol
  have hsplit0two := opsReadsAbove_eq_two_split 0 p.ops hrun
  have hqreserve : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 + cancels ≤
      opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem, cancels] at *
    omega
  obtain ⟨full, cheap, hfull, hcheapCover, hboth⟩ := CheapScan.combined_cover 4 p hrun
  have hspan := ExactProducts.spans_outputs p hrun hcol
  have hfullInc := FreshForms.frequent_operand_cover _ full frequent hspan hfull hnd hfreq
  have hcheapInc := FreshForms.frequent_operand_cover _ cheap frequent hspan hcheapCover hnd hfreq
  have hdual : 960 + 10 * frequent.length ≤
      4 * (traceNonMulQZero 0 initMem p.ops + traceMulQZero 4 initMem p.ops + 36) +
        16 * prod + 8 * cancels := by
    dsimp only [prod, initMem, cancels] at hboth hfullInc hcheapInc ⊢
    omega
  obtain ⟨cover9, hcover9, hcost9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  have hinc9 := FreshForms.frequent_operand_cover _ cover9 frequent hspan hcover9 hnd hfreq
  have hpaired9 : 568 + frequent.length ≤
      4 * (r₉ + traceNonMulQZero 1 initMem p.ops + cancels) + 8 * prod := by
    dsimp only [prod, initMem, cancels, r₉] at hcost9 hinc9 hbudget9 ⊢
    omega
  have htwo (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      TwoFinalCuts.loss (traceCount isQNonZero 4 initMem p.ops) ≤
        traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops := by
    have h := TwoFinalCuts.small_quadratic_budget p hlen_in hnd_in hrun hcol hq
    exact hqz_sp4 ▸ h

  by_cases reached : 445 ≤ p.cost
  · exact reached
  have hcap : opsReadsAbove 0 p +
      (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
      (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
       traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 383 := by
    dsimp only [prod, initMem, r₉] at *
    unfold opsReadsAbove at hcw9 hcw16 hspill25 htier ⊢
    omega
  let H := StrictTierCovers.incidence frequent.length prod
  let G := (frequent.length + 3) / 4
  have hI : frequent.length + G + 120 ≤ H := by
    dsimp only [H, G, StrictTierCovers.incidence]
    omega
  have hP : 40 ≤ prod ∨ 121 ≤ H := by
    by_cases hx : prod < 40
    · exact Or.inr (by simp only [H, StrictTierCovers.incidence, ite_eq_left hx]; exact Nat.le_max_right _ _)
    · exact Or.inl (by omega)
  obtain ⟨hcombined4, hpaired4, hhall4⟩ :=
    StrictTierCovers.at_tier 4 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9, hpairS9, hhallS9⟩ :=
    StrictTierCovers.at_tier 9 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  have hcreate4 := (StrictTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).2.2
  have hcreate9 := (StrictTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).2.2
  apply False.elim
  apply StrictCounts.counts frequent.length (traceNonMulQZero 0 initMem p.ops)
    (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
    (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
    prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G
  · exact htouched 1
  · exact htouched 4
  · omega
  · exact hexit4
  · dsimp only [initMem] at *; omega
  · omega
  · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
  · omega
  · omega
  · omega
  · dsimp only [G]; omega
  · exact hI
  · dsimp only [prod, cancels, initMem, H] at hpaired4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hcombined9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
  · exact hoverlap
  · exact htwo
  · exact hP
  · dsimp only [prod, initMem, H] at hcreate4 hrecs_32 ⊢
    rcases hcreate4 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · dsimp only [prod, initMem, H, r₉] at hcreate9 hrecs_32 hbudget9 ⊢
    rcases hcreate9 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Matmul4x4.LowerBound
