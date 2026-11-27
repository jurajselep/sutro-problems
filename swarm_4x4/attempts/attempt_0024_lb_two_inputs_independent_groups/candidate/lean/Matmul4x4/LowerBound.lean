import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.FreshForms

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

private theorem tier4_joint (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1) (hnd : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hout : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    89 ≤ 3 * traceNonMulQZero 4 m p.ops + traceMulQZero 4 m p.ops +
      traceCount isQNonZero 4 m p.ops := by
  dsimp only
  by_cases hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 4
  · obtain ⟨w₁, w₂, q₂, e, h₁, he, h₂, hq₂, ht⟩ :=
      LoomisWhitney.two_seg_loomis_whitney 4 5 (by decide) p hlen hpos hnd hrun hout
    change 20 ≤ 4 + w₁ at h₁
    have he8 : e ≤ 8 := by omega
    have hd : 22 ≤ LoomisWhitney.minDimLW (11 - e) + e := by
      match e, he8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
    change LoomisWhitney.minDimLW (11 - e) + e ≤ 4 + q₂ + w₂ at h₂
    omega
  · obtain ⟨w₁, w₂, q₂, e, h₁, he, h₂, hq₂, ht⟩ :=
      LoomisWhitney.two_seg_loomis_whitney 4 13 (by decide) p hlen hpos hnd hrun hout
    change 32 ≤ 4 + w₁ at h₁
    omega

/-- The tier-four cut, the untouched-input dichotomy, and the cost of new linear
    operands bound the combined read cost of the first three tiers. -/
def bestLBScore : Nat := 388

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
  have hnm04 := traceNonMulQZero_mono (show 0 ≤ 4 by omega) p.ops initMem
  have hnm14 := traceNonMulQZero_mono (show 1 ≤ 4 by omega) p.ops initMem
  have h30 := essMulWedges_len_ge_30 p hrun hcol
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hjoint := tier4_joint p hlen_in hpos_in hnd_in hrun hcol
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
  have hcw4 := CutwidthM1.cutwidth_tier4_ge_44 p hlen_in hnd_in hrun hcol
  have hdisj := UntouchedRank.input_or_wedge_bound p hlen_in hpos_in hnd_in hrun hcol
  have htwo := UntouchedRank.two_input_or_wedge_bound p hlen_in hpos_in hnd_in hrun hcol
  have hnew : 31 ≤ (collectEssMulWedges initMem p.ops p.outputs).length ∨
      180 ≤ opsReadsAbove 0 p := by
    by_cases hbig : 31 ≤ (collectEssMulWedges initMem p.ops p.outputs).length
    · exact Or.inl hbig
    · right
      have heq : (collectEssMulWedges initMem p.ops p.outputs).length = 30 := by
        dsimp only [initMem] at *; omega
      have hr := FreshForms.thirty_reads p hrun hcol heq
      dsimp only [initMem] at hrecs_32
      omega
  unfold opsReadsAbove at hnew htier hcw4 hcw9 hcw16
  unfold bestLBScore
  dsimp only [initMem] at *
  rcases hdisj with h | h
  · rcases hnew with hnew | hnew <;> omega
  · -- The branch with an untouched input costs at least 391.
    suffices 391 ≤ p.cost by omega
    rcases htwo with ht | ht
    · have hn0 := ht 0
      have hn1 := ht 1
      omega
    · omega

end Matmul4x4.LowerBound
