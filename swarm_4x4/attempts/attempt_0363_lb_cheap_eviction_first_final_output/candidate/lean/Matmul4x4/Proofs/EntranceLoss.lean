import Matmul4x4.Proofs.TwoFinalCuts

namespace Matmul4x4.Proofs.EntranceLoss

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.TwoFinalCuts Classical

/-- High reads of addresses already overwritten in the current interval. -/
noncomputable def localReads (P : Poly → Prop) (S : Nat) : Mem → List Nat → List Inst → Nat
  | _, _, [] => 0
  | m, written, i :: rest =>
    readPredCount P S m ((instSrcs i).filter (fun a => decide (a ∈ written))) +
      match stepInst m 0 i with
      | some (m', _) => localReads P S m' (instDst i :: written) rest
      | none => 0

private theorem one_step {α : Type} (P : Poly → Prop) (S : Nat)
    (m : Mem) (written src : List Nat) (entry : Nat → Option α)
    (h : ∀ a x, entry a = some x →
      ∃ v, memGet m a = some v ∧ a > S ∧ a ∉ written ∧ P v) :
    (myFilterMap entry src).length +
      readPredCount P S m (src.filter (fun a => decide (a ∈ written))) ≤
        readPredCount P S m src := by
  induction src with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    by_cases hw : a ∈ written
    · have he : entry a = none := by
        cases he : entry a with
        | none => rfl
        | some x => exact False.elim ((h a x he).choose_spec.2.2.1 hw)
      simp only [myFilterMap, he, List.filter_cons, decide_eq_true hw, ite_true,
        readPredCount, sumList_cons] at *
      omega
    · simp only [List.filter_cons, decide_eq_false hw, Bool.false_eq_true, ite_false]
      cases he : entry a with
      | none =>
        simp only [myFilterMap, he]
        unfold readPredCount at ih ⊢
        simp only [sumList_cons]
        omega
      | some x =>
        obtain ⟨v, hv, hg, _, hp⟩ := h a x he
        simp only [myFilterMap, he, List.length_cons]
        unfold readPredCount at ih ⊢
        simp only [sumList_cons, hv]
        rw [b2n_decide_pos ⟨hg, hp⟩]
        omega

theorem quadratic_local_loss (S : Nat) (ops : List Inst) (m : Mem) (written : List Nat) :
    (collectSeg2Hyb S m written ops).length + localReads isQNonZero S m written ops ≤
      traceCount isQNonZero S m ops := by
  induction ops generalizing m written with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    have hs : (stepHybReads S written m (instSrcs i)).length +
        readPredCount isQNonZero S m ((instSrcs i).filter (fun a => decide (a ∈ written))) ≤
        readPredCount isQNonZero S m (instSrcs i) := by
      unfold stepHybReads
      apply one_step
      intro a x hx
      cases hm : memGet m a with
      | none => simp [hm] at hx
      | some v =>
        simp only [hm] at hx
        split at hx
        · rename_i ht
          obtain ⟨hg, hn, hq⟩ := of_decide_eq_true ht
          exact ⟨v, rfl, hg, hn, hq⟩
        · contradiction
    simp only [collectSeg2Hyb, List.length_append, localReads, traceCount]
    cases he : stepInst m 0 i with
    | none => simpa [he] using hs
    | some result =>
      obtain ⟨m', c'⟩ := result
      have hn := ih m' (instDst i :: written)
      simp only []
      omega

private theorem linear_step (S : Nat) (m : Mem) (total written src : List Nat)
    (sub : ∀ a ∈ written, a ∈ total) :
    (stepWrQZReads S total written m src).length +
      readPredCount isQZero S m (src.filter (fun a => decide (a ∈ written))) ≤
        wrPredCount S total m src := by
  induction src with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    unfold stepWrQZReads wrPredCount at ih ⊢
    by_cases hw : a ∈ written
    · have ht := sub a hw
      simp only [List.filter_cons, decide_eq_true hw, ite_true]
      unfold readPredCount at ih ⊢
      cases hm : memGet m a with
      | none => simpa [myFilterMap, sumList_cons, hm] using ih
      | some v =>
        have hd : (a > S ∧ a ∈ total ∧ isQZero v) = (a > S ∧ isQZero v) :=
          propext ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht, h.2⟩⟩
        have hn : ¬ (a > S ∧ a ∈ total ∧ a ∉ written ∧ isQZero v) := fun h => h.2.2.1 hw
        simp only [myFilterMap, sumList_cons, hm, decide_eq_false hn, Bool.false_eq_true,
          ite_false, hd]
        omega
    · simp only [List.filter_cons, decide_eq_false hw, Bool.false_eq_true, ite_false]
      cases hm : memGet m a with
      | none => simpa [myFilterMap, sumList_cons, hm] using ih
      | some v =>
        by_cases h : a > S ∧ a ∈ total ∧ isQZero v
        · have h' : a > S ∧ a ∈ total ∧ a ∉ written ∧ isQZero v :=
            ⟨h.1, h.2.1, hw, h.2.2⟩
          simp only [myFilterMap, sumList_cons, hm, decide_eq_true h', ite_true,
            List.length_cons, b2n_decide_pos h]
          omega
        · have h' : ¬ (a > S ∧ a ∈ total ∧ a ∉ written ∧ isQZero v) :=
            fun x => h ⟨x.1, x.2.1, x.2.2.2⟩
          simpa [myFilterMap, sumList_cons, hm, h, h', b2n] using ih

theorem linear_local_loss (S : Nat) (ops : List Inst) (m : Mem) (total written : List Nat)
    (sub : ∀ a ∈ written, a ∈ total) :
    (collectSeg2WrQZ S m total written ops).length + localReads isQZero S m written ops ≤
      traceWrNonMulQZero S m total ops + traceWrMulQZero S m total ops := by
  induction ops generalizing m total written with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    have hs := linear_step S m total written (instSrcs i) sub
    simp only [collectSeg2WrQZ, List.length_append, localReads, traceWrNonMulQZero, traceWrMulQZero]
    cases he : stepInst m 0 i with
    | none => cases isMulInst i <;> simpa [he] using hs
    | some result =>
      obtain ⟨m', c'⟩ := result
      have hn := ih m' (instDst i :: total) (instDst i :: written) (by
        intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub _ h))
      cases isMulInst i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Total high reads of still-original inputs, before collapsing repeated uses. -/
noncomputable def originalReads (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) : Nat :=
  sumList (fun a => traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops)
    (inputs.filter (fun a => decide (a > S)))

private noncomputable def originalSlots (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) : Nat :=
  sumList (fun a => b2n (decide
    (traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0)))
    (inputs.filter (fun a => decide (a > S)))

/-- Each interval uses one slot per original input, even if it reads that input
    several times. Every use after the first belongs to the loss for this block. -/
noncomputable def originalRepeats (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) : Nat :=
  originalReads S inputs m written ops - originalSlots S inputs m written ops

private theorem slots_le_reads (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) :
    originalSlots S inputs m written ops ≤ originalReads S inputs m written ops := by
  unfold originalSlots originalReads
  apply sumList_le
  intro a _
  by_cases hh : traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0
  · rw [b2n_decide_pos hh]; omega
  · rw [b2n_decide_neg hh]; omega

private theorem original_budget {p : Program} (S : Nat) (pre ops : List Inst)
    {m : Mem} {c : Nat} (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c)) :
    let w := writtenAfter [] pre
    traceWrNonMulQZero S m w ops + traceWrMulQZero S m w ops +
      originalReads S p.inputs m w ops ≤ traceCount isQZero S m ops := by
  let high := p.inputs.filter (fun a => decide (a > S))
  let w := writtenAfter [] pre
  have hpay := wr_add_unw_le_traceQZero S ops (noDup_filter _ hnd : NoDup high)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2) m w (by
      intro a ha hn
      rw [runOps_not_dst_eq pre hp (fun h =>
        hn ((mem_writtenAfter_iff [] pre a).mpr (Or.inl h)))]
      obtain ⟨v,hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length from hlen)
        (mem_filter_imp _ ha).1
      exact ⟨v,hv,(initMem_validDeg_and_qZero p.inputs _ _ hv).2⟩)
  have hpart := traceQZero_eq_nonMul_add_mul S ops m
  change traceWrNonMulQZero S m w ops + traceWrMulQZero S m w ops +
    originalReads S p.inputs m w ops ≤ _
  unfold originalReads
  rw [sumList_add]
  omega

theorem linear_entrance_budget {p : Program} (S : Nat) (pre ops : List Inst)
    {m : Mem} {c : Nat} (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c)) :
    (intervalLinears S p.inputs pre ops m).length + localReads isQZero S m [] ops +
      originalRepeats S p.inputs m (writtenAfter [] pre) ops ≤ traceCount isQZero S m ops := by
  let w := writtenAfter [] pre
  have he := intervalLinears_le S p.inputs pre ops m
  change (intervalLinears S p.inputs pre ops m).length ≤
    originalSlots S p.inputs m w ops + (collectSeg2WrQZ S m w [] ops).length at he
  have hlocal := linear_local_loss S ops m w [] (by simp)
  have hraw := original_budget S pre ops hlen hnd hp
  have hslot := slots_le_reads S p.inputs m w ops
  change _ + originalRepeats S p.inputs m w ops ≤ _
  unfold originalRepeats
  change traceWrNonMulQZero S m w ops + traceWrMulQZero S m w ops +
    originalReads S p.inputs m w ops ≤ _ at hraw
  omega

theorem quadratic_entrance_budget (S : Nat) (ops : List Inst) (m : Mem) :
    (intervalHybrids S m ops).length + localReads isQNonZero S m [] ops ≤
      S + traceCount isQNonZero S m ops := by
  have hlocal := quadratic_local_loss S ops m []
  have he := intervalHybrids_le S m ops
  omega

theorem prefix_entrance_budget {p : Program} (S : Nat) (pre : List Inst)
    (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs) :
    let initial := List.zip p.inputs (symbolicInputs 4)
    prefixInputs S p.inputs pre + localReads isQZero S initial [] pre +
      originalRepeats S p.inputs initial [] pre ≤ traceCount isQZero S initial pre := by
  let initial := List.zip p.inputs (symbolicInputs 4)
  let R := originalReads S p.inputs initial [] pre
  let E := originalSlots S p.inputs initial [] pre
  have hlocal := linear_local_loss S pre initial [] [] (by simp)
  have hraw := original_budget S [] pre hlen hnd (m := initial) (c := 0) (by rfl)
  have hslot := slots_le_reads S p.inputs initial [] pre
  change E + localReads isQZero S initial [] pre + (R - E) ≤ _
  change traceWrNonMulQZero S initial [] pre + traceWrMulQZero S initial [] pre +
    R ≤ traceCount isQZero S initial pre at hraw
  change _ ≤ traceCount isQZero S initial pre
  change E ≤ R at hslot
  omega

noncomputable def linearLoss (S : Nat) (inputs : List Nat) (m : Mem)
    (pre ops : List Inst) : Nat :=
  localReads isQZero S m [] ops + originalRepeats S inputs m (writtenAfter [] pre) ops

end Matmul4x4.Proofs.EntranceLoss
