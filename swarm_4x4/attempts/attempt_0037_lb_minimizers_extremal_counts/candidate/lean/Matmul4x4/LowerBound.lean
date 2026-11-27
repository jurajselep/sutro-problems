import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.CheapForms
import Matmul4x4.Proofs.WeightedQuadratic

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

private theorem small_tiers (c n₀ n₁ n₄ m₀ m₄ q₀ q₁ q₄ t₀ prod : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (hcut : 95 ≤ 3*n₄ + m₄ + 4*q₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hsplit : t₀ = n₀ + m₀ + q₀) (hm : 2*prod ≤ m₀) (hq : 32 ≤ q₁)
    (hw : 2*prod+64 ≤ q₀+2*q₁) :
    322 ≤ t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄) := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  omega

/-- The weighted quadratic-read bound and the four-cell operand cover give a cost floor of 426. -/
def bestLBScore : Nat := 426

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
  have hsplit25 := opsReadsAbove_eq_two_split 25 p.ops hrun
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hqz25 := traceQZeroAbove_ge_sub 25 p hrun hcol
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
    UntouchedRank.missed_directions_all p hlen_in hpos_in hnd_in hrun hcol
  have hcheap := CheapForms.cheap_reads 4 p hrun hcol frequent hnd hfreq
  have hcut := LoomisWhitney.lw_tier4_a4_ge_95 p hlen_in hpos_in hnd_in hrun hcol
  let prod := (collectEssMulWedges initMem p.ops p.outputs).length
  have hread₀ : traceNonMulQZero 0 initMem p.ops + 2 * prod + 64 ≤ opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem] at *
    omega
  have hcover : 536 + 5 * frequent.length ≤ 2 * opsReadsAbove 0 p +
      2 * traceMulQZero 4 initMem p.ops + 4 * prod := by
    dsimp only [prod, initMem] at *
    omega
  have hpot_final : lowPot finalMem p.outputs = 0 := by
    classical
    unfold lowPot
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hlive, hlow⟩ := mem_filter_imp _ ha
    have hout := (mem_dedupNat _).mp hlive
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.outputs hout
    obtain ⟨v, hm, _, hdim⟩ := (of_decide_eq_true hlow : isLowCell finalMem _)
    have hfinal := hnth_out idx hidx
    rw [hfinal] at hm
    cases Option.some.inj hm
    have hidx16 : idx < 16 := by omega
    have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx) = cOutIdx ⟨idx, hidx16⟩ := by
      have : idx = 4 * (idx / 4) + idx % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx / 4, by omega⟩ ⟨idx % 4, by omega⟩
    rw [hq] at hdim
    exact cOutIdx_not_imDimLe_7 ⟨idx, hidx16⟩ (imDimLe_mono (by omega) hdim)
  have hweighted := qLive_weighted_telescoping p.ops initMem finalMem 0 opsCost p.outputs []
    hrun hvd0 hseen0
  have hhigh := (creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs).2
  have hw : 2 * prod + 64 ≤ traceCount isQNonZero 0 initMem p.ops +
      2 * traceCount isQNonZero 1 initMem p.ops := by
    dsimp only [prod, initMem] at *
    omega
  have hsplit_two := opsReadsAbove_eq_two_split 0 p.ops hrun
  have hsplit : opsReadsAbove 0 p = traceNonMulQZero 0 initMem p.ops +
      traceMulQZero 0 initMem p.ops + traceCount isQNonZero 0 initMem p.ops := by
    unfold opsReadsAbove
    dsimp only [initMem] at *
    omega
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hcut hread₀ hcover hsplit hm0 (by
      dsimp only [initMem] at *
      omega) hw
  unfold opsReadsAbove at hsmall htier hcw9 hcw16
  unfold bestLBScore
  dsimp only [prod, initMem] at *
  omega

end Matmul4x4.LowerBound
