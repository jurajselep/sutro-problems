import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.OverwriteSaturation

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical

private theorem essential_shares (u : Fin 32) (addr : Nat) (ops : List Inst) :
    ∀ {mem finalMem : Mem} {cost finalCost : Nat} (written outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      invUnwU u addr written mem →
      (∀ v, addr ∉ written → memGet mem addr = some v → lOfPoly v = unitVec u) →
      traceUnwNonMulHits addr mem written ops = 0 →
      ∀ w ∈ collectEssMulWedges mem ops outLive, hasU u w = true →
        w.1 = unitVec u ∨ w.2 = unitVec u := by
  induction ops with
  | nil => simp [collectEssMulWedges]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost written outLive hrun hvd hinv hhome hzero
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceUnwNonMulHits, hs0] at hzero
      have hstep : (if isMulInst inst then 0 else unwAddrHits addr written (instSrcs inst)) = 0 := by omega
      have hr : traceUnwNonMulHits addr mem' (instDst inst :: written) rest = 0 := by omega
      have hhome' : ∀ v, addr ∉ instDst inst :: written → memGet mem' addr = some v →
          lOfPoly v = unitVec u := by
        intro v hn hv
        rw [stepInst_other_eq hs (fun he => hn (he ▸ List.Mem.head written))] at hv
        exact hhome v (fun hw => hn (List.Mem.tail _ hw)) hv
      have iht := ih (instDst inst :: written) outLive hrun (stepInst_preserves_validDeg hvd hs)
        (invUnwU_step_preserved hs hvd hinv hstep) hhome' hr
      have shareSrc : ∀ a v, memGet mem a = some v → lOfPoly v u = true → lOfPoly v = unitVec u := by
        intro a v hm hu
        obtain ⟨rfl, hn, _⟩ := hinv a v hm hu
        exact hhome v hn hm
      simp only [collectEssMulWedges, hs0]
      cases inst with
      | copy => exact iht
      | add => exact iht
      | sub => exact iht
      | mul d s1 s2 =>
        obtain ⟨v1, v2, prod, hm1, hm2, _, rfl⟩ := stepInst_mul_inv hs
        simp only [hm1, hm2, memGet_memSet_eq]
        split
        · intro w hw htag
          rcases List.mem_cons.mp hw with rfl | htail
          · change (lOfPoly v1 u || lOfPoly v2 u) = true at htag
            rcases Bool.or_eq_true_iff.mp htag with h1 | h2
            · exact Or.inl (shareSrc _ _ hm1 h1)
            · exact Or.inr (shareSrc _ _ hm2 h2)
          · exact iht _ htail htag
        · exact iht

private theorem nodup_map_on {α β : Type} (f : α → β) (xs : List α)
    (hnd : NoDup xs) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have hab := hinj a (List.Mem.head _) b (List.Mem.tail _ hb) he.symm
    exact hnd.1 (hab ▸ hb)

/-- A nonmultiplication read of a written version must be charged separately
    from any nonmultiplication read of an original input. Directions which
    missed their original read still occur in at least four exact products. -/
theorem written_read_reserve (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1) (hnd : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ ds : List LinVec, ds.Nodup ∧
      (∀ S : Nat, 32 - S + traceWrNonMulQZero S m [] p.ops ≤
        ds.length + traceNonMulQZero S m p.ops) ∧
      ∀ e ∈ ds, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length := by
  classical
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  let miss (a : Nat) := decide (traceUnwNonMulHits a m [] p.ops = 0)
  let missed := p.inputs.filter miss
  let touched := p.inputs.filter (fun a => !(miss a))
  have hpartition : p.inputs.length = missed.length + touched.length :=
    filter_partition_length _ _ _ (fun _ _ => rfl)
  have htnd : NoDup touched := noDup_filter _ hnd
  have hbound (s : Nat) : 32 - s + traceWrNonMulQZero s m [] p.ops ≤
      missed.length + traceNonMulQZero s m p.ops := by
    let xs := touched.filter (fun a => decide (a > s))
    have hgt := countGt_ge_sub s touched (fun a ha => hpos _ (mem_filter_imp _ ha).1) htnd
    have hcount := filter_gt_len_eq_countGt s touched
    have hsum := sumList_le (fun _ : Nat => 1) (fun a => traceUnwNonMulHits a m [] p.ops) xs (by
      intro a ha
      have ha' : a ∈ touched := (mem_filter_imp _ ha).1
      have hn := (mem_filter_imp _ ha').2
      change (!(decide (traceUnwNonMulHits a m [] p.ops = 0))) = true at hn
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
      omega)
    have hub := (wr_add_unw_le_traceQZero s p.ops (noDup_filter _ htnd)
      (fun a (ha : a ∈ xs) => of_decide_eq_true (mem_filter_imp _ ha).2) m [] (by
        intro a (ha : a ∈ xs) _
        have ha' : a ∈ p.inputs := (mem_filter_imp _ (mem_filter_imp _ ha).1).1
        obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys (vs := symbolicInputs 4) (by rw [hlen]; rfl) ha'
        exact ⟨v, hv, (initMem_validDeg_and_qZero p.inputs a v hv).2⟩)).1
    rw [sumList_const, Nat.one_mul] at hsum
    change xs.length = countGt s touched at hcount
    change traceWrNonMulQZero s m [] p.ops +
      sumList (fun a => traceUnwNonMulHits a m [] p.ops) xs ≤ traceNonMulQZero s m p.ops at hub
    omega
  have hidx (a : Nat) (ha : a ∈ p.inputs) : ∃ u : Fin 32, nthDef 0 p.inputs u.val = a := by
    obtain ⟨i, hi, he⟩ := exists_nthDef_of_mem 0 p.inputs ha
    exact ⟨⟨i, hlen ▸ hi⟩, he⟩
  let idx (a : Nat) := if ha : a ∈ p.inputs then (hidx a ha).choose else (0 : Fin 32)
  have hget (a : Nat) (ha : a ∈ p.inputs) : nthDef 0 p.inputs (idx a).val = a := by
    simp only [idx, dite_eq_left ha]
    exact (hidx a ha).choose_spec
  let dir (a : Nat) := unitVec (idx a)
  let ds := missed.map dir
  refine ⟨ds, ?_, ?_, ?_⟩
  · apply nodup_map_on dir missed (noDup_filter _ hnd)
    intro a ha b hb he
    have hu := congrFun he (idx a)
    change (idx a == idx a) = (idx a == idx b) at hu
    have hi : idx a = idx b := eq_of_beq (by simpa using hu.symm)
    rw [← hget a (mem_filter_imp _ ha).1, ← hget b (mem_filter_imp _ hb).1, hi]
  · intro S
    simpa [ds] using hbound S
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    have ha' : a ∈ p.inputs := (mem_filter_imp _ ha).1
    have hzero : traceUnwNonMulHits a m [] p.ops = 0 := of_decide_eq_true (mem_filter_imp _ ha).2
    have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
      fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
    have hhome : ∀ v, a ∉ ([] : List Nat) → memGet m a = some v → lOfPoly v = unitVec (idx a) := by
      intro v _ hv
      obtain ⟨i, hi, haddr, hpoly⟩ :=
        memGet_zip_index (vs := symbolicInputs 4) (by rw [hlen]; rfl) hv
      have hie : i = (idx a).val := nthDef_inj_of_noDup 0 p.inputs hnd i (idx a).val hi
        (by rw [hlen]; exact (idx a).isLt) (haddr.trans (hget a ha').symm)
      rw [← hpoly, hie]
      funext j
      rw [lOfPoly_symbolicInputs4 (idx a).isLt]
      exact BEq.comm
    have hinv : invUnwU (idx a) a [] m := by
      intro b v hm hu
      obtain ⟨he, hz⟩ := invU_initMem p.inputs hlen (idx a) b v hm hu
      exact ⟨he.trans (hget a ha'), by simp, hz⟩
    have hshare := essential_shares (idx a) a p.ops [] p.outputs hrun hvd hinv hhome hzero
    have hfour := wedges_filter_hasU_ge_4 (idx a) ws (ExactProducts.spans_outputs p hrun hcol)
    apply Nat.le_trans hfour
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun w hw hh =>
      decide_eq_true (hshare w ((ExactProducts.sublist p.ops m p.outputs).subset hw) hh))

set_option pp.fullNames true in
#print axioms written_read_reserve

end Matmul4x4.Proofs.OverwriteSaturation
