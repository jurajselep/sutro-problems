import Matmul4x4.Proofs.FourCellHall
import Matmul4x4.Proofs.FiveFamilyCounts
import Matmul4x4.Proofs.SmallProductTierCovers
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

namespace Matmul4x4.Proofs.FiveFamilyProgram

open Classical
open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

/-- The compressed supplies remove every positive-frequency family at cap 447. -/
private theorem compressed_family (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H vertices : Nat)
    (family : FiveFamilyCounts.Family prod c vertices)
    (touch1 : 31 ≤ c + n₁) (touch4 : 28 ≤ c + n₄)
    (cut4 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (exit4 : 12 ≤ e₄) (spill4 : 13 ≤ q₄ + e₄)
    (reserve0 : n₀ + 3*prod + d + 32 ≤ t₀)
    (reserve1 : prod + 2*d + 32 ≤ 2*q₁)
    (cap : n₁+n₄+m₄+q₄+t₀+prod+q₁+e₄+r₉ ≤ 386)
    (floor : c + (c+3)/4 + 120 ≤ H)
    (vis : prod ≤ 38 → 122+c+c/4 ≤ H)
    (tier9 : H + 22 ≤ c+n₁+2*prod+r₉+d)
    (hall4 : 2*H+24 ≤ c+2*n₀+2*m₄+4*prod+2*d)
    (hall9 : 2*H+76 ≤ 3*c+2*n₀+4*prod+2*r₉+2*d)
    (cv4 : n₄ < 28 → vertices+3 ≤ n₁+m₄+d+4)
    (cv9 : vertices+22 ≤ n₁+r₉+d) :
    prod = 36 ∧ c = 0 ∧ vertices = 50 := by
  rcases family with f | f | f | f | f
  · exact f
  all_goals
    exfalso
    obtain ⟨rfl,rfl,rfl⟩ := f
    try have small := vis (by decide)
    by_cases short : n₄ < 28
    · have compressed := cv4 short
      omega
    · omega

/-- Every program at cost at most 447 has a single remaining physical endpoint profile.
The product list and its distinct endpoint count belong to the given program. -/
theorem program_families (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost ≤ 447) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      ws.length = 36 ∧ freq.length = 0 ∧
        SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd = 50 := by
  dsimp only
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
  have hreserve := joint_quadratic_reads_reserved p hrun hcol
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
  have htwo (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      TwoFinalCuts.loss (traceCount isQNonZero 4 initMem p.ops) ≤
        traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops := by
    have h := TwoFinalCuts.small_quadratic_budget p hlen_in hnd_in hrun hcol hq
    exact hqz_sp4 ▸ h

  have hcap : opsReadsAbove 0 p +
      (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
      (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
       traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 386 := by
    dsimp only [prod, initMem, r₉] at *
    unfold opsReadsAbove at hcw9 hcw16 hspill25 htier ⊢
    omega
  let H := SmallProductTierCovers.incidence frequent.length prod
  let G := (frequent.length + 3) / 4
  have hI : frequent.length + G + 120 ≤ H := by
    dsimp only [H, G, SmallProductTierCovers.incidence, StrictTierCovers.incidence]
    omega
  have hP : 40 ≤ prod ∨ 121 ≤ H := by
    by_cases hx : prod < 40
    · apply Or.inr
      change 121 ≤ SmallProductTierCovers.incidence frequent.length prod
      unfold SmallProductTierCovers.incidence StrictTierCovers.incidence
      rw [ite_eq_left hx]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · exact Or.inl (by omega)
  obtain ⟨hcombined4, hpaired4, hhall4⟩ :=
    SmallProductTierCovers.at_tier 4 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9, hpairS9, hhallS9⟩ :=
    SmallProductTierCovers.at_tier 9 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  have hcreate4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).2.2
  have hcreate9 := (SmallProductTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).2.2
  let ws := collectEssMulWedgesExact initMem p.ops p.outputs
  let vertices := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
  have vmin (ys : List LinVec) (cov : ∀ w ∈ ws, w.1∈ys ∧ w.2∈ys) : vertices ≤ ys.length :=
    SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd ys cov
  obtain ⟨ks,hks,hcov⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hphys := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger ws ks frequent
    (ExactProducts.spans_outputs p hrun hcol) hcov hnd hfreq
  obtain ⟨k4,cover4,bound4⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  obtain ⟨k9,cover9,bound9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  obtain ⟨full,cheap,hfull,hcheap,both⟩ := CheapScan.combined_cover 9 p hrun
  have dv4 := vmin k4 cover4
  have dv9 := vmin k9 cover9
  have dvf := vmin full hfull
  have dvc := vmin cheap hcheap
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  have hcopyR4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).1
  have family : FiveFamilyCounts.Family prod frequent.length vertices := by
    apply FiveFamilyCounts.classify frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
      prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G vertices
    · exact htouched 1
    · exact htouched 4
    · exact hcut3
    · exact hexit4
    · dsimp only [initMem] at *; omega
    · exact hcw9
    · omega
    · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
    · omega
    · dsimp only [G]; omega
    · dsimp only [G]; omega
    · exact hI
    · dsimp only [prod, cancels, initMem, H] at hpaired4 ⊢; omega
    · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
    · dsimp only [prod, cancels, initMem, H, r₉] at hcombined9 hbudget9 ⊢; omega
    · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
    · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
    · dsimp only [prod, initMem, H] at hcopyR4 hrecs_32 ⊢; omega
    · dsimp only [vertices,H,ws,prod] at hphys hks ⊢; omega
    · dsimp only [initMem,cancels] at bound4 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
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

    · by_cases vis : prod ≤ 38 ∨ 4*prod < 152+3*frequent.length+(frequent.length+3)/4
      · apply Or.inr
        have hl : 122+frequent.length+frequent.length/4 ≤ H := by
          unfold H SmallProductTierCovers.incidence
          rw [ite_eq_left vis]
          exact Nat.le_max_right _ _
        omega
      · exact Or.inl ⟨by dsimp only [G]; omega, by omega⟩
  obtain ⟨z4, cov4, cap4⟩ := FourCellHall.compressed_cover 4 (by decide) p hlen_in hpos_in hnd_in hrun hcol
  obtain ⟨z9, cov9, cap9⟩ := FourCellHall.compressed_cover 9 (by decide) p hlen_in hpos_in hnd_in hrun hcol
  have limit4 := vmin z4 cov4
  have limit9 := vmin z9 cov9
  have touch4 := htouched 4
  have touch9 := htouched 9
  have cover4short : traceNonMulQZero 4 initMem p.ops < 28 →
      vertices + 3 ≤ 4 + traceMulQZero 4 initMem p.ops +
        traceNonMulQZero 1 initMem p.ops + cancels := by
    intro short
    dsimp only [initMem, cancels] at *
    simp only [Nat.reduceSub, ite_eq_left short] at cap4
    omega
  have cover9tight (hc : frequent.length ≤ 3) :
      vertices + 22 ≤ traceNonMulQZero 1 initMem p.ops + r₉ + cancels := by
    dsimp only [initMem, r₉, cancels] at *
    unfold opsReadsAbove
    simp only [Nat.reduceSub] at cap9 touch9
    by_cases short : traceNonMulQZero 9 (List.zip p.inputs (symbolicInputs 4)) p.ops < 23
    · simp only [ite_eq_left short] at cap9
      omega
    · simp only [ite_eq_right short, Nat.add_zero] at cap9
      omega
  refine ⟨frequent, hnd, hfreq, ?_⟩
  have hc : frequent.length ≤ 3 := by
    rcases family with f | f | f | f | f <;> omega
  have cover9tight := cover9tight hc
  have vis : prod ≤ 38 → 122+frequent.length+frequent.length/4 ≤ H := by
    intro small
    unfold H SmallProductTierCovers.incidence
    rw [ite_eq_left (Or.inl small)]
    exact Nat.le_max_right _ _
  apply compressed_family frequent.length (traceNonMulQZero 0 initMem p.ops)
    (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
    (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
    prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H vertices family
  · exact htouched 1
  · exact htouched 4
  · exact hcut3
  · exact hexit4
  · dsimp only [initMem] at *; omega
  · omega
  · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
  · omega
  · exact hI
  · exact vis
  · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
  · intro short
    have compressed := cover4short short
    omega
  · exact cover9tight

end Matmul4x4.Proofs.FiveFamilyProgram
