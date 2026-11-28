import Matmul4x4.Proofs.NestedPivotResidency

namespace Matmul4x4.Proofs.NestedInputReserve

open Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney

private theorem addrHits_le_count (a : Nat) (written xs : List Nat) :
    unwAddrHits a written xs ≤ xs.count a := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    rw [List.count_cons]
    unfold unwAddrHits at ih ⊢
    rw [sumList_cons]
    by_cases h : b = a
    · subst b
      by_cases hw : a ∈ written <;> simp [b2n, hw] at ih ⊢ <;> omega
    · simp [h, b2n] at ih ⊢ <;> omega

private theorem typedHits_le_count (a : Nat) (ops : List Inst) (m : Mem) (written : List Nat) :
    traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops ≤ (allSrcs ops).count a := by
  induction ops generalizing m written with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [traceUnwNonMulHits, traceUnwMulHits, allSrcs, List.count_append]
    have hhead := addrHits_le_count a written (instSrcs i)
    cases he : stepInst m 0 i with
    | none => cases isMulInst i <;> simp <;> omega
    | some mc =>
      obtain ⟨m', c⟩ := mc
      have htail := ih m' (instDst i :: written)
      cases isMulInst i <;> simp <;> omega

/-- Every other resident in a band contributes a distinct read or exit.
    The remaining budget bounds the full multiplicity of the chosen address. -/
theorem address_reserve (p : Program) (post : List Inst)
    (decomp : ∃ pre, p.ops = pre ++ post) (keep : Nat → Bool) (a : Nat)
    (hka : keep a = true) :
    (allSrcs p.ops ++ p.outputs).count a +
      NestedPivotResidency.count keep (liveTau post p.outputs) ≤
      NestedPivotResidency.count keep (allSrcs p.ops ++ p.outputs) + 1 := by
  obtain ⟨pre, hpre⟩ := decomp
  let xs := (allSrcs p.ops ++ p.outputs).filter keep
  let others := (liveTau post p.outputs).filter (fun b => keep b && decide (b ≠ a))
  have othLen : ((liveTau post p.outputs).filter keep).length ≤ others.length + 1 := by
    have part := filter_partition_length (fun b => decide (b = a)) (fun b => decide (b ≠ a))
      ((liveTau post p.outputs).filter keep) (by
        intro b _
        by_cases h : b = a <;> simp [h])
    have few : (((liveTau post p.outputs).filter keep).filter (fun b => decide (b = a))).length ≤ 1 := by
      change _ ≤ [a].length
      apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter keep (noDup_dedupNat (liveAt post p.outputs))))
      intro b hb
      simpa using (List.mem_filter.mp hb).2
    have heq : ((liveTau post p.outputs).filter keep).filter (fun b => decide (b ≠ a)) = others := by
      simp only [others, List.filter_filter, Bool.and_comm]
    rw [heq] at part
    omega
  have othRead : others.length ≤ (xs.filter (fun b => decide (b ≠ a))).length := by
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro b hb
    obtain ⟨hb, hk⟩ := List.mem_filter.mp hb
    obtain ⟨hkeep, hne⟩ := Bool.and_eq_true_iff.mp hk
    have hs := liveAt_sub_allSrcs_append_outs post p.outputs ((mem_dedupNat _).mp hb)
    have hall : b ∈ allSrcs p.ops ++ p.outputs := by
      rw [hpre, allSrcs_append, List.append_assoc]
      exact List.mem_append_right _ hs
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hall, hkeep⟩, hne⟩
  have allCount : xs.count a + (xs.filter (fun b => decide (b ≠ a))).length = xs.length := by
    rw [List.count_eq_length_filter]
    have part := filter_partition_length (fun b => b == a) (fun b => decide (b ≠ a)) xs (by
      intro b _
      by_cases h : b = a <;> simp [h])
    exact part.symm
  rw [List.count_filter hka] at allCount
  change _ + ((liveTau post p.outputs).filter keep).length ≤ xs.length + 1
  omega

/-- Up to two spare reads in a band cannot pay for four multiplication
    reads of any one original input. -/
theorem input_reserve (p : Program) (hv : ValidMatmul4x4 p)
    (post : List Inst) (decomp : ∃ pre, p.ops = pre ++ post)
    (keep : Nat → Bool)
    (budget : NestedPivotResidency.count keep (allSrcs p.ops ++ p.outputs) ≤
      NestedPivotResidency.count keep (liveTau post p.outputs) + 2) :
    let init := List.zip p.inputs (symbolicInputs 4)
    ∀ a ∈ p.inputs, keep a = true →
      1 ≤ traceUnwNonMulHits a init [] p.ops := by
  dsimp only
  intro a ha hka
  obtain ⟨hlen, _, _, f, cf, hrun, hcol⟩ := unpack_valid p hv
  have reserve := address_reserve p post decomp keep a hka
  rw [List.count_append] at reserve
  obtain ⟨u, hu, he⟩ := exists_nthDef_of_mem 0 p.inputs ha
  rw [hlen] at hu
  have amplification := unw_input_4read p hlen hrun hcol ⟨u, hu⟩
  dsimp only at amplification
  rw [he] at amplification
  have upper := typedHits_le_count a p.ops (List.zip p.inputs (symbolicInputs 4)) []
  omega

private theorem reads_eq (p : Program) (s : Nat) :
    NestedPivotResidency.count (fun a => decide (s < a)) (allSrcs p.ops ++ p.outputs) =
      opsReadsAbove s p + exitReadsAbove s p := by
  unfold NestedPivotResidency.count opsReadsAbove exitReadsAbove
  rw [sumList_ops_eq_countGt_allSrcs, ← countGt_append]
  exact filter_gt_len_eq_countGt s _

private theorem live_low (p : Program) (hv : ValidMatmul4x4 p) (s : Nat)
    (pre post : List Inst) (hops : p.ops = pre ++ post)
    (width : (liveTau post p.outputs).length = 35) :
    35 - s ≤ NestedPivotResidency.count (fun a => decide (s < a)) (liveTau post p.outputs) := by
  obtain ⟨_, _, _, f, cf, hrun, hcol⟩ := unpack_valid p hv
  rw [hops] at hrun
  obtain ⟨m, c, _, hpost⟩ := runOps_append pre post hrun
  have pos (a : Nat) (ha : a ∈ liveTau post p.outputs) : a ≥ 1 := by
    rcases List.mem_append.mp (liveAt_sub_allSrcs_append_outs post p.outputs
      ((mem_dedupNat _).mp ha)) with hi | ho
    · exact allSrcs_pos_of_runOps post hpost a hi
    · exact (collectOutputs_props p.outputs hcol).2.1 a ho
  unfold NestedPivotResidency.count
  rw [filter_gt_len_eq_countGt]
  rw [← width]
  exact countGt_ge_sub s _ pos (noDup_dedupNat _)

/-- At the same instruction boundary, the two low bands are full.
    Above 16 every original input has a nonmultiplication read and at most
    two total occurrences. Above 25 its only occurrence is an operand read,
    so an original address there cannot also be an exit. -/
theorem tight_nested_input_cut (p : Program) (hv : ValidMatmul4x4 p)
    (r16 : opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20)
    (r25 : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧
      let post := i :: tail
      let final := NestedPivotResidency.permanent post p.outputs
      let need := NestedPivotResidency.operands post p.outputs
      let init := List.zip p.inputs (symbolicInputs 4)
      let cnt := NestedPivotResidency.count
      cnt NestedPivotResidency.low final + cnt NestedPivotResidency.low need = 4 ∧
      cnt NestedPivotResidency.middle final + cnt NestedPivotResidency.middle need = 5 ∧
      (∀ keep : Nat → Bool,
        cnt keep (allSrcs pre) + cnt keep need + (if keep (instDst i) then 1 else 0) ≤
          cnt keep (allSrcs p.ops)) ∧
      (∀ a ∈ p.inputs, 16 < a →
        1 ≤ traceUnwNonMulHits a init [] p.ops ∧ (allSrcs p.ops ++ p.outputs).count a ≤ 2) ∧
      (∀ a ∈ p.inputs, 25 < a →
        traceUnwNonMulHits a init [] p.ops = 1 ∧ traceUnwMulHits a init [] p.ops = 0 ∧ a ∉ p.outputs) := by
  obtain ⟨pre,i,tail,hops,low,middle,width,_,_,charge⟩ :=
    NestedPivotResidency.tight_nested_cut p hv r25
  have hwidth : (liveTau (i :: tail) p.outputs).length = 35 := by
    have hp := NestedPivotResidency.live_partition (fun _ => true) (i :: tail) p.outputs
      (by
        obtain ⟨_, _, _, _, _, _, hcol⟩ := unpack_valid p hv
        exact (noDup_outputs_of_valid hcol).2.2)
    have filt (xs : List Nat) : (xs.filter (fun _ => true)) = xs :=
      List.filter_eq_self.mpr (by simp)
    simpa only [NestedPivotResidency.count, filt, width] using hp
  have h16 := live_low p hv 16 pre (i :: tail) hops hwidth
  have h25 := live_low p hv 25 pre (i :: tail) hops hwidth
  let keep16 := fun a => decide (16 < a)
  let keep25 := fun a => decide (25 < a)
  have h16' := reads_eq p 16
  have h25' := reads_eq p 25
  have hn16 := input_reserve p hv (i :: tail) ⟨pre,hops⟩ keep16 (by
    dsimp [keep16]
    omega)
  have hn25 := input_reserve p hv (i :: tail) ⟨pre,hops⟩ keep25 (by
    dsimp [keep25]
    omega)
  refine ⟨pre,i,tail,hops,low,middle,charge,?_,?_⟩
  · intro a ha hgt
    have h := address_reserve p (i :: tail) ⟨pre,hops⟩ keep16 a (decide_eq_true hgt)
    dsimp [keep16] at h
    exact ⟨hn16 a ha (decide_eq_true hgt), by omega⟩
  · intro a ha hgt
    have h := address_reserve p (i :: tail) ⟨pre,hops⟩ keep25 a (decide_eq_true hgt)
    dsimp [keep25] at h
    have hn := hn25 a ha (decide_eq_true hgt)
    have hm := typedHits_le_count a p.ops (List.zip p.inputs (symbolicInputs 4)) []
    rw [List.count_append] at h
    exact ⟨by omega, by omega, List.count_eq_zero.mp (by omega)⟩

end Matmul4x4.Proofs.NestedInputReserve
