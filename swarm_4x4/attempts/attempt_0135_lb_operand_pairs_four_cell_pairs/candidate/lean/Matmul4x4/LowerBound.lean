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

set_option maxHeartbeats 8000000 in
private theorem small_tiers (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 760 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 590 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      524 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 568 + c ≤ 4*(r₉+n₁+d)+8*prod)
    (hhall : 264 ≤ 2*(m₄+n₀+d)+4*prod)
    (hhall₉ : 316 ≤ 2*(r₉+c+n₀+d)+4*prod)
    (htwo : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄) :

    382 ≤ t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    have hnew := htwo hq
    have hcases : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      simp [TwoFinalCuts.loss] at hnew <;>
      rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind

set_option maxHeartbeats 8000000 in
private theorem small_tier_frontier (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d z a clean : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 760 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 590 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      524 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 568 + c ≤ 4*(r₉+n₁+d)+8*prod)
    (hhall : 264 ≤ 2*(m₄+n₀+d)+4*prod)
    (hhall₉ : 316 ≤ 2*(r₉+c+n₀+d)+4*prod)
    (htwo : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)
    (hcost : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 382)
    (hz : n₀ + 3*prod + 32 + z ≤ t₀)
    (hfull₄ : 240 + 2*((5*c+3)/4) ≤ n₀+m₄+36+z+4*prod)
    (hfull₉ : 240 + 2*((5*c+3)/4) ≤ n₀+r₉+c+10+z+4*prod)
    (htouch : 32 ≤ clean + a)
    (hnew₄ : 240 + 2*((5*c+3)/4) + a ≤ 2*(4+m₄+n₀)+z+4*prod)
    (hnew₉ : 240 + 2*((5*c+3)/4) + a ≤ 2*(r₉+c+n₀-22)+z+4*prod)
    (hclean₉ : 240 + 2*((5*clean+3)/4) + a ≤ 2*(r₉+c+n₀-22)+z+4*prod) :

    prod = 36 ∧ z = 0 ∧ a = 32 ∧ clean = 0 := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  have hr : 22 ≤ r₉ + c + n₀ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    have hnew := htwo hq
    have hcases : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      simp [TwoFinalCuts.loss] at hnew <;>
      rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind

/-- Essential products, their eventual low-rank reads, the four- and nine-cell operand covers, and the first spill above address 25 jointly bound read cost. -/
def bestLBScore : Nat := 443

theorem cost_and_operand_frontier (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    p.cost ≥ bestLBScore ∧ (p.cost ≤ 443 →
      (collectEssMulWedgesExact m p.ops p.outputs).length = 36 ∧
      QuadraticReserve.cancellationAt 0 m p.ops = 0 ∧
      traceAddSubQZero m p.ops = 32) := by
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
  obtain ⟨hcheap, hcharge⟩ := CheapForms.cheap_reads_exact 4 p hrun hcol frequent hnd hfreq
  let prod := (collectEssMulWedgesExact initMem p.ops p.outputs).length
  have hsub := (ExactProducts.sublist p.ops initMem p.outputs).length_le
  have hjoint := joint_quadratic_reads p hrun hcol
  have hread₀ : traceNonMulQZero 0 initMem p.ops + 2 * prod + 64 ≤ opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem] at *
    omega
  have hlive := traceLowQAbove_0_ge_essential_products p hrun hcol
  have hh := (creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs).2
  have hproduct : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 ≤ opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem] at *
    omega
  have hcover : 536 + 5 * frequent.length ≤ 2 * opsReadsAbove 0 p +
      2 * traceMulQZero 4 initMem p.ops + 4 * prod := by
    dsimp only [prod, initMem] at *
    omega
  have hcharged : 538 + 5 * frequent.length ≤ 2 * opsReadsAbove 0 p +
      2 * traceMulQZero 4 initMem p.ops + 4 * prod ∨
      408 + 5 * frequent.length ≤ 2 * traceNonMulQZero 0 initMem p.ops +
        2 * traceMulQZero 4 initMem p.ops + 8 * prod := by
    dsimp only [prod, initMem] at *
    rcases hcharge with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨pairCover, hpairCover, hpairCost⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  have hpairInc := FreshForms.frequent_operand_cover _ pairCover frequent
    (ExactProducts.spans_outputs p hrun hcol) hpairCover hnd hfreq
  have hreserve := joint_quadratic_reads_reserved p hrun hcol
  have hapaired : 528 + 5 * frequent.length ≤
      4 * (traceNonMulQZero 1 initMem p.ops + traceMulQZero 4 initMem p.ops +
        traceCount isQNonZero 1 initMem p.ops) + 6 * prod := by
    dsimp only [prod, initMem] at hpairCost hpairInc hreserve ⊢
    omega
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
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
  have hcharged9 : 590 + 3 * frequent.length ≤ 2 * opsReadsAbove 0 p + 2 * r₉ + 4 * prod ∨
      524 + 3 * frequent.length ≤ 2 * opsReadsAbove 0 p + 2 * r₉ + 2 * prod := by
    have hcharge9 := (CheapForms.cheap_reads_exact 9 p hrun hcol frequent hnd hfreq).2
    dsimp only [prod, initMem, r₉] at hcharge9 hbudget9 hproduct hrecs_32 ⊢
    rcases hcharge9 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hmix0 := OperandMixing.reads 4 p hlen_in hrun hcol
  change 544 + 8 * (buildCreations initMem [] p.ops).length ≤
    4 * (opsReadsAbove 0 p + traceMulQZero 4 initMem p.ops + 4) at hmix0
  have hmix : 196 ≤ opsReadsAbove 0 p + traceMulQZero 4 initMem p.ops := by
    omega
  have hc4 := CleanBasis.tier 4 p hlen_in hrun hcol frequent hnd hfreq
  have hc9 := CleanBasis.tier 9 p hlen_in hrun hcol frequent hnd hfreq
  have hcopy4 : 656 + 3*frequent.length ≤ 2*opsReadsAbove 0 p +
        2*traceNonMulQZero 0 initMem p.ops + 4*traceMulQZero 4 initMem p.ops + 4*prod := by
    dsimp only [prod, initMem] at hc4 hrecs_32 ⊢
    omega
  have hcopy9 : 760 ≤ 2*opsReadsAbove 0 p + 2*traceNonMulQZero 0 initMem p.ops
        + 4*r₉ + frequent.length + 4*prod := by
    dsimp only [prod, initMem,r₉] at hc9 hbudget9 hrecs_32 ⊢
    omega
  have hhall := CheapScan.hall_bound p hlen_in hrun hcol
  have htwo (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      TwoFinalCuts.loss (traceCount isQNonZero 4 initMem p.ops) ≤
        traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops := by
    have h := TwoFinalCuts.small_quadratic_budget p hlen_in hnd_in hrun hcol hq
    exact hqz_sp4 ▸ h
  have hhall9 : 316 ≤ 2*(r₉ + frequent.length + traceNonMulQZero 0 initMem p.ops + cancels) + 4*prod := by
    obtain ⟨cc,hmem,hcost⟩ := CheapScan.hall_cover 9 p hrun
    obtain ⟨clean,htouch,hfreq'⟩ := CleanBasis.cover p hlen_in hrun hcol cc hmem
    dsimp only [prod, initMem, cancels, r₉] at hcost htouch hfreq' hbudget9 ⊢
    omega
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hread₀ hproduct hcover hjoint hcharged hapaired hcut3 hexit4 hspill hoverlap
    hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve hreserve hdual hpaired9 hhall hhall9 htwo
  unfold opsReadsAbove at hsmall htier hcw9 hcw16 hspill25
  constructor
  · unfold bestLBScore
    dsimp only [prod, initMem] at *
    omega
  · intro hcap
    let z := QuadraticReserve.cancellationAt 0 initMem p.ops
    have hz₀ := QuadraticReserve.reserve_zero p hrun hcol
    have hz : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 + z ≤ opsReadsAbove 0 p := by
      unfold opsReadsAbove
      dsimp only [prod, initMem, z] at *
      omega
    have hfull_at (S : Nat) :
        240 + 2*((5*frequent.length+3)/4) ≤ traceNonMulQZero 0 initMem p.ops +
          traceMulQZero S initMem p.ops + 32 + S + z + 4*prod := by
      obtain ⟨ff,cc,hf,hcc,hcost⟩ := CheapScan.combined_cover_at S 0 (by decide) p hrun
      have hf' := FreshForms.frequent_operand_cover _ ff frequent hspan hf hnd hfreq
      have hc' := FreshForms.frequent_operand_cover _ cc frequent hspan hcc hnd hfreq
      dsimp only [prod, initMem, z] at *
      omega
    have hfull4 := hfull_at 4
    have hfull9 : 240 + 2*((5*frequent.length+3)/4) ≤ traceNonMulQZero 0 initMem p.ops +
        r₉ + frequent.length + 10 + z + 4*prod := by
      have h := hfull_at 9
      omega
    obtain ⟨cc₄,hcc₄,hcost₄⟩ := CheapScan.hall_cover_at 4 0 (by decide) p hrun
    obtain ⟨cc₉,hcc₉,hcost₉⟩ := CheapScan.hall_cover_at 9 0 (by decide) p hrun
    obtain ⟨clean,htouch,hclean⟩ := CleanBasis.cover p hlen_in hrun hcol cc₉ hcc₉
    have hinc₄ := FreshForms.frequent_operand_cover _ cc₄ frequent hspan hcc₄ hnd hfreq
    have hinc₉ := FreshForms.frequent_operand_cover _ cc₉ frequent hspan hcc₉ hnd hfreq
    have hnew₄ : 240 + 2*((5*frequent.length+3)/4) + traceAddSubQZero initMem p.ops ≤
        2*(4 + traceMulQZero 4 initMem p.ops + traceNonMulQZero 0 initMem p.ops) + z + 4*prod := by
      dsimp only [prod, initMem, z] at *
      omega
    have hnew₉ : 240 + 2*((5*frequent.length+3)/4) + traceAddSubQZero initMem p.ops ≤
        2*(r₉ + frequent.length + traceNonMulQZero 0 initMem p.ops - 22) + z + 4*prod := by
      dsimp only [prod, initMem, z] at *
      omega
    have hclean₉ : 240 + 2*((5*clean+3)/4) + traceAddSubQZero initMem p.ops ≤
        2*(r₉ + frequent.length + traceNonMulQZero 0 initMem p.ops - 22) + z + 4*prod := by
      dsimp only [prod, initMem, z] at *
      omega
    have hsum : opsReadsAbove 0 p +
        (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
        (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
          traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 382 := by
      unfold opsReadsAbove
      dsimp only [prod, initMem, r₉] at *
      omega
    obtain ⟨hp, hzero, ha, _⟩ := small_tier_frontier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (htouched 0) (htouched 1) (htouched 4) hread₀ hproduct hcover hjoint hcharged
      hapaired hcut3 hexit4 hspill hoverlap hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve
      hreserve hdual hpaired9 hhall hhall9 htwo hsum hz hfull4 hfull9 htouch hnew₄ hnew₉ hclean₉
    exact ⟨hp, hzero, ha⟩

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  (cost_and_operand_frontier p hv).1

end Matmul4x4.LowerBound
