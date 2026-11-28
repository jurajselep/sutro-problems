import Matmul4x4.Proofs.ComponentTrace

namespace Matmul4x4.Proofs.ComponentSupply
open Classical Matmul4x4.Spec Algebra Pigeonhole FourUse CopyCharge ComponentTrace ComponentHall

private theorem filter_le {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have head := h x (List.mem_cons_self)
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] at head ⊢ <;> omega

private def rep (k : Nat) : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩

private theorem rep_val {p : Partition} {k : Nat} (h : k ∈ p.kept) : (rep k).val = k := by
  obtain ⟨u,hu,_⟩ := p.representative k h
  have lt := u.isLt
  exact Nat.mod_eq_of_lt (hu ▸ lt)

private theorem rep_label {p : Partition} {k : Nat} (h : k ∈ p.kept) : p.label (rep k) = k := by
  obtain ⟨u,hu,hc⟩ := p.representative k h
  have he : rep k = u := Fin.ext ((rep_val h).trans hu.symm)
  exact he ▸ hc

private def single (p : Partition) (k : Nat) : Prop :=
  ∀ i, p.label i = k → i = rep k

private noncomputable def selects (p : Partition) (v : LinVec) : Nat :=
  if h : p.Confined v then Classical.choose h else 32

private theorem selects_eq {p : Partition} {v : LinVec} (h : p.Confined v)
    {i : Fin 32} (hi : v i = true) : selects p v = p.label i := by
  unfold selects
  rw [dif_pos h]
  exact (Classical.choose_spec h i hi).symm

private theorem unit_eq {p : Partition} {v : LinVec} {k : Nat}
    (h : p.Confined v) (hs : single p k) (hr : p.label (rep k) = k)
    (hv : v (rep k) = true) : v = unitVec (rep k) := by
  obtain ⟨l,hl⟩ := h
  have eq := hl (rep k) hv
  rw [hr] at eq
  funext i
  by_cases e : i = rep k
  · subst i
    simp [hv,unitVec]
  · have hf : v i = false := Bool.eq_false_iff.mpr (fun hh => e (hs i ((hl i hh).trans eq.symm)))
    simpa [hf,unitVec] using (beq_false_of_ne e).symm

private noncomputable def demand (p : Partition) (k : Nat) : Nat :=
  if single p k then 4 else 6

private theorem demand_sum (p : Partition) (ks : List Nat) :
    6*ks.length = (ks.map (demand p)).sum + 2*(ks.filter fun k => decide (single p k)).length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : single p k <;> simp [h,demand] <;> omega

theorem partition_slots (p : Partition) (ws : List ProductOperands)
    (conf : ∀ w ∈ ws, p.Confined w.1 ∧ p.Confined w.2)
    (span : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter fun w => decide (w.1 = e ∨ w.2 = e)).length) ∧
      6*p.kept.length ≤ 2*ws.length + 2*freq.length := by
  let ks := p.kept.filter fun k => decide (single p k)
  let freq := ks.map (unitVec ∘ rep)
  have confSlot (v : LinVec) (h : v ∈ operandUses ws) : p.Confined v := by
    obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp h
    obtain he | he := (show v = w.1 ∨ v = w.2 by simpa using hv)
    · exact he ▸ (conf w hw).1
    · exact he ▸ (conf w hw).2
  have slots := pooled_slots (selects p) (demand p) p.kept (operandUses ws) p.distinct (by
    intro k hk
    have hr := rep_label hk
    by_cases hs : single p k
    · simp only [demand, if_pos hs]
      apply Nat.le_trans (singleton_slots (rep k) ws span)
      apply filter_le
      intro v hv hp
      simp [selects_eq (confSlot v hv) hp, hr]
    · have two : ∃ i, p.label i = k ∧ i ≠ rep k := by
        simpa [single] using hs
      obtain ⟨i,hi,hn⟩ := two
      simp only [demand, if_neg hs]
      apply Nat.le_trans (pair_slots i (rep k) hn ws span)
      apply filter_le
      intro v hv hp
      rcases Bool.or_eq_true_iff.mp hp with hp | hp
      · simp [selects_eq (confSlot v hv) hp, hi]
      · simp [selects_eq (confSlot v hv) hp, hr])
  refine ⟨freq, ?_, ?_, ?_⟩
  · have nd : ks.Nodup := p.distinct.sublist List.filter_sublist
    apply List.Pairwise.map (R := fun a b : Nat => a ≠ b ∧ a ∈ p.kept ∧ b ∈ p.kept)
    · intro a b ⟨hab,ha,hb⟩ he
      have hu := congrFun he (rep a)
      change unitVec (rep a) (rep a) = unitVec (rep b) (rep a) at hu
      simp [unitVec] at hu
      exact hab ((rep_val ha).symm.trans ((congrArg Fin.val hu).trans (rep_val hb)))
    · exact List.Pairwise.imp_of_mem
        (fun ha hb hn => ⟨hn,(List.mem_filter.mp ha).1,(List.mem_filter.mp hb).1⟩) nd
  · intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    obtain ⟨hke,hs⟩ := List.mem_filter.mp hk
    have hr := rep_label hke
    apply Nat.le_trans (wedges_filter_hasU_ge_4 (rep k) ws span)
    apply filter_le
    intro w hw ht
    rcases Bool.or_eq_true_iff.mp ht with x | x
    · simp [unit_eq (conf w hw).1 (of_decide_eq_true hs) hr x]
    · simp [unit_eq (conf w hw).2 (of_decide_eq_true hs) hr x]
  · rw [operandUses_length] at slots
    have sum := demand_sum p p.kept
    simp only [freq,List.length_map]
    change 6*p.kept.length ≤ 2*ws.length + 2*ks.length
    change 6*p.kept.length = _ + 2*ks.length at sum
    omega


/-- The arrival and exact-port matchings share the actual pure-add reserve.
Singleton components give frequent operand directions even if they were read by an ADD. -/
theorem program_budget (p : Program) (hv : ValidMatmul4x4 p) :
    let m := p.inputs.zip (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let S := 4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops
    1920 + 22*D ≤ 30*S + 26*ws.length ∧
    (ws.length ≤ 38 → 1930 + 22*D ≤ 30*S + 26*ws.length) := by
  intro m ws D S
  obtain ⟨_,_,_,_,_,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨part,conf,pay⟩ := program_partition p hv
  obtain ⟨freq,nd,hfreq,slots⟩ := partition_slots part ws conf (ExactProducts.spans_outputs p hr hc)
  obtain ⟨ks,hlen,cov⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  obtain ⟨cc,hcover,hpay⟩ := MixedSupply.hall_cover 4 p false hr
  have le : D ≤ cc.length := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd cc hcover
  have freqBase := FreshForms.frequent_operand_cover ws ks freq
    (ExactProducts.spans_outputs p hr hc) cov nd hfreq
  have freqStrong := SmallProductTierCovers.stronger ws ks freq
    (ExactProducts.spans_outputs p hr hc) cov nd hfreq
  change ks.length = D at hlen
  rw [hlen] at freqBase freqStrong
  change 64 ≤ 2*part.kept.length + traceAddSubQZero m p.ops + MixedSupply.mixed m p.ops at pay
  change 2*cc.length + traceAddSubQZero m p.ops + MixedSupply.mixed m p.ops ≤ 2*S at hpay
  refine ⟨by omega, fun small => ?_⟩
  have strong := freqStrong (Or.inl small)
  omega

#print axioms program_budget
end Matmul4x4.Proofs.ComponentSupply
