import Matmul4x4.Proofs.DistinctOperandList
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
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+2*q₄)
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 756 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 588 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 564 + c ≤ 4*(r₉+n₁+d)+8*prod) :

    379 ≤ t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind

set_option maxHeartbeats 8000000 in
private theorem saturation_at_438 (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d distinct : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (_hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+2*q₄)
    (_hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 756 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 588 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 564 + c ≤ 4*(r₉+n₁+d)+8*prod)
    (hinc : 120 ≤ distinct + 2*prod)
    (h4 : 2*distinct ≤ n₀+m₄+36+2*d)
    (h9 : distinct+21 ≤ r₉+c+n₁+d)
    (hcap : t₀+n₁+prod+q₁+n₄+m₄+q₄+e₄+r₉ ≤ 379) :

    c = 0 ∧ 36 ≤ prod ∧ prod ≤ 38 ∧ distinct + 2*prod = 120 := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
/-- Essential products, their eventual low-rank reads, the four- and nine-cell operand covers, and the first spill above address 25 jointly bound read cost. -/
def bestLBScore : Nat := 438

open DistinctOperandList

private theorem operandList_contains {ws : List (LinVec × LinVec)} {w : LinVec × LinVec}
    (hw : w ∈ ws) : w.1 ∈ operandList ws ∧ w.2 ∈ operandList ws := by
  induction ws with
  | nil => simp at hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with rfl | ht
    · simp [operandList]
    · obtain ⟨hl, hr⟩ := ih ht
      simp [operandList, hl, hr]

private theorem bound_and_saturation (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore ∧
    (p.cost ≤ 438 →
      let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
      ∀ ks : List LinVec, NoDup ks → (∀ x, x ∈ ks ↔ x ∈ operandList ws) →
        36 ≤ ws.length ∧ ws.length ≤ 38 ∧ ks.length + 2 * ws.length = 120) := by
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
  have hspill25 := FirstSpill.tier25_ge_eight p hrun hcol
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
  have hexit9 : 7 ≤ exitReadsAbove 9 p := by
    have h := countGt_ge_sub 9 p.outputs hout_pos hnd_out
    unfold exitReadsAbove
    omega
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hqz_sp9 := traceQZero_eq_nonMul_add_mul 9 p.ops initMem
  dbg_trace "checkpoint 1"
  have hbudget9 : 30 + traceMulQZero 9 initMem p.ops ≤
      frequent.length + (opsReadsAbove 9 p + exitReadsAbove 9 p) := by
    have htouch9 := htouched 9
    unfold opsReadsAbove
    dsimp only [initMem] at *
    omega
  let r₉ := opsReadsAbove 9 p + exitReadsAbove 9 p
  let cancels := cancellationReads initMem p.ops
  dbg_trace "checkpoint 2"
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
  dbg_trace "checkpoint 0"
  have hcheapInc := FreshForms.frequent_operand_cover _ cheap frequent hspan hcheapCover hnd hfreq
  have hdual : 960 + 10 * frequent.length ≤
      4 * (traceNonMulQZero 0 initMem p.ops + traceMulQZero 4 initMem p.ops + 36) +
        16 * prod + 8 * cancels := by
    dsimp only [prod, initMem, cancels] at hboth hfullInc hcheapInc ⊢
    omega
  obtain ⟨cover9, hcover9, hcost9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  have hinc9 := FreshForms.frequent_operand_cover _ cover9 frequent hspan hcover9 hnd hfreq
  have hpaired9 : 564 + frequent.length ≤
      4 * (r₉ + traceNonMulQZero 1 initMem p.ops + cancels) + 8 * prod := by
    dsimp only [prod, initMem, cancels, r₉] at hcost9 hinc9 hbudget9 ⊢
    omega
  have hcharged9 : 588 + 3 * frequent.length ≤ 2 * opsReadsAbove 0 p + 2 * r₉ + 4 * prod ∨
      522 + 3 * frequent.length ≤ 2 * opsReadsAbove 0 p + 2 * r₉ + 2 * prod := by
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
  have hcopy9 : 756 ≤ 2*opsReadsAbove 0 p + 2*traceNonMulQZero 0 initMem p.ops
        + 4*r₉ + frequent.length + 4*prod := by
    dsimp only [prod, initMem,r₉] at hc9 hbudget9 hrecs_32 ⊢
    omega
  dbg_trace "checkpoint 3"
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hread₀ hproduct hcover hjoint hcharged hapaired hcut3 hexit4 hspill hoverlap
    hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve hreserve hdual hpaired9
  dbg_trace "checkpoint 4"
  constructor
  · unfold opsReadsAbove at hsmall htier hcw9 hcw16 hspill25
    unfold bestLBScore
    dsimp only [prod, initMem] at *
    omega
  · dbg_trace "checkpoint 5"
    intro hcap
    let ws := collectEssMulWedgesExact initMem p.ops p.outputs
    change ∀ ks : List LinVec, NoDup ks → (∀ x, x ∈ ks ↔ x ∈ operandList ws) →
      36 ≤ ws.length ∧ ws.length ≤ 38 ∧ ks.length + 2 * ws.length = 120
    intro ks hks hmem
    dbg_trace "checkpoint 6"
    have hlen (xs : List LinVec) (h : ∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) :
        ks.length ≤ xs.length :=
      noDup_sublist_le vZero hks fun x hx => operandList_subset ws xs h x ((hmem x).mp hx)
    dbg_trace "checkpoint 7"
    have hksCover (w : LinVec × LinVec) (hw : w ∈ ws) : w.1 ∈ ks ∧ w.2 ∈ ks := by
      simp only [hmem]
      exact operandList_contains hw
    dbg_trace "checkpoint 8"
    have hinc := FreshForms.frequent_operand_cover ws ks frequent hspan hksCover hnd hfreq
    have hf := hlen full hfull
    have hc := hlen cheap hcheapCover
    have h9 := hlen cover9 hcover9
    dbg_trace "checkpoint 9"
    have hbudget :
        opsReadsAbove 0 p + traceNonMulQZero 1 initMem p.ops + prod +
          traceCount isQNonZero 1 initMem p.ops + traceNonMulQZero 4 initMem p.ops +
          traceMulQZero 4 initMem p.ops + traceCount isQNonZero 4 initMem p.ops +
          exitReadsAbove 4 p + r₉ ≤ 379 := by
      unfold opsReadsAbove at htier hcw16 hspill25 ⊢
      dsimp only [prod, initMem, r₉] at *
      omega
    dbg_trace "checkpoint 10"
    have hInc : 120 ≤ ks.length + 2*prod := by
      change 480 + 5 * frequent.length ≤ 4 * ks.length + 8 * prod at hinc
      omega
    dbg_trace "checkpoint 11"
    have hDistinct4 : 2*ks.length ≤ traceNonMulQZero 0 initMem p.ops +
        traceMulQZero 4 initMem p.ops + 36 + 2*cancels := by
      change full.length + cheap.length ≤ traceNonMulQZero 0 initMem p.ops +
        traceMulQZero 4 initMem p.ops + 36 + 2*cancels at hboth
      omega
    dbg_trace "checkpoint 12"
    have hDistinct9 : ks.length+21 ≤ r₉+frequent.length+
        traceNonMulQZero 1 initMem p.ops+cancels := by
      change cover9.length ≤ 9 + traceMulQZero 9 initMem p.ops +
        traceNonMulQZero 1 initMem p.ops + cancels at hcost9
      omega
    dbg_trace "checkpoint 13"
    have hsat := saturation_at_438 _ _ _ _ _ _ _ _ _ _ _ _ _
      (htouched 0) (htouched 1) (htouched 4) hread₀ hproduct hcover hjoint hcharged
      hapaired hcut3 hexit4 hspill hoverlap hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve
      hreserve hdual hpaired9 hInc hDistinct4 hDistinct9 hbudget
    dbg_trace "checkpoint 14"
    exact hsat.2

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore := (bound_and_saturation p hv).1

/-- A program at the current cost bound saturates the count of distinct
    directions selected by the fifteen nonzero binary characters. -/
theorem exact_operand_saturation_at_438 (p : Program) (hv : ValidMatmul4x4 p)
    (hcap : p.cost ≤ 438) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∀ ks : List LinVec, NoDup ks → (∀ x, x ∈ ks ↔ x ∈ operandList ws) →
      36 ≤ ws.length ∧ ws.length ≤ 38 ∧ ks.length + 2 * ws.length = 120 :=
  (bound_and_saturation p hv).2 hcap

end Matmul4x4.LowerBound
