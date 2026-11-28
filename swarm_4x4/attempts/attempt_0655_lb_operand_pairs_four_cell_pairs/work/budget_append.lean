
private theorem coord_partition (label : Fin 32 → Nat) (ks : List Nat) (xs : List (Fin 32))
    (nd : ks.Nodup) (cov : ∀ u ∈ xs, label u ∈ ks) :
    (ks.map (fun k => (xs.filter (fun u => label u == k)).length)).sum = xs.length := by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xt => exact False.elim (by simpa using cov x List.mem_cons_self)
  | cons k kt ih =>
    let yes := fun u => label u == k
    let no := fun u => !(yes u)
    have part := filter_partition_length yes no xs (fun _ _ => rfl)
    have tail := ih (xs.filter no) (List.nodup_cons.mp nd).2 (by
      intro u hu
      have ⟨hm,hn⟩ := List.mem_filter.mp hu
      rcases List.mem_cons.mp (cov u hm) with he|he
      · simp [no,yes,he] at hn
      · exact he)
    have equal : kt.map (fun j => ((xs.filter no).filter (fun u => label u == j)).length) =
        kt.map (fun j => (xs.filter (fun u => label u == j)).length) := by
      apply List.map_congr_left
      intro j hj
      have ne : k ≠ j := fun he => (List.nodup_cons.mp nd).1 (he ▸ hj)
      congr 1
      rw [List.filter_filter]
      apply List.filter_congr
      intro u _
      by_cases e : label u = j
      · simp [no,yes,e,Ne.symm ne]
      · simp [e,beq_false_of_ne e]
    rw [equal] at tail
    simp only [List.map_cons,List.sum_cons]
    change (xs.filter yes).length + _ = xs.length
    omega

private def coords (p : Partition) (k : Nat) : List (Fin 32) :=
  (finList 32).filter fun u => p.label u == k

private theorem coords_mem {p : Partition} {u : Fin 32} {k : Nat} :
    u ∈ coords p k ↔ p.label u = k := by
  simp [coords, List.mem_filter, show ∀ i : Fin 32, i ∈ finList 32 from by decide]

private theorem coords_ne_zero {p : Partition} {k : Nat} (hk : k ∈ p.kept) :
    (coords p k).length ≠ 0 := by
  have hm := coords_mem.mpr (rep_label hk)
  intro h
  rw [List.length_eq_zero_iff.mp h] at hm
  exact List.not_mem_nil hm

private theorem coords_single {p : Partition} {k : Nat} (hk : k ∈ p.kept)
    (h : (coords p k).length = 1) : single p k := by
  obtain ⟨u,he⟩ := List.length_eq_one_iff.mp h
  have hr := coords_mem.mpr (rep_label hk)
  intro j hj
  have hj' := coords_mem.mpr hj
  rw [he] at hr hj'
  exact (List.mem_singleton.mp hj').trans (List.mem_singleton.mp hr).symm

private noncomputable def portDemand (p : Partition) (k : Nat) : Nat :=
  if h : k = 32 then (coords p k).length
  else (coords p k).length + 4 - (if single p k then 1 else 0)

private theorem sum_demand (p : Partition) (ks : List Nat) (h : 32 ∉ ks) :
    (ks.map (fun k => (coords p k).length)).sum + 4*ks.length =
      (ks.map (portDemand p)).sum + (ks.filter (fun k => decide (single p k))).length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have nh : k ≠ 32 := fun he => h (he ▸ List.mem_cons_self)
    have th : 32 ∉ ks := fun m => h (List.mem_cons_of_mem k m)
    have eq := ih th
    by_cases hs : single p k <;> simp [portDemand,nh,hs] <;> omega

/-- Every coordinate class contributes its dimension plus port redundancy.
The auxiliary quadratic class is included in the same disjoint port pool. -/
theorem partition_code_slots (p : Partition) (ws : List ProductOperands)
    (conf : ∀ w ∈ ws, p.Confined w.1 ∧ p.Confined w.2)
    (span : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter fun w => decide (w.1 = e ∨ w.2 = e)).length) ∧
      32 + 4*p.kept.length ≤ 2*ws.length + freq.length := by
  let ks := p.kept.filter fun k => decide (single p k)
  let freq := ks.map (unitVec ∘ rep)
  have confSlot (v : LinVec) (h : v ∈ operandUses ws) : p.Confined v := by
    obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp h
    obtain he | he := (show v = w.1 ∨ v = w.2 by simpa using hv)
    · exact he ▸ (conf w hw).1
    · exact he ▸ (conf w hw).2
  have notaux : 32 ∉ p.kept := by
    intro h
    obtain ⟨u,hu,_⟩ := p.representative 32 h
    have lt := u.isLt
    omega
  have nd : (32 :: p.kept).Nodup := List.nodup_cons.mpr ⟨notaux,p.distinct⟩
  have slots := pooled_slots (selects p) (portDemand p) (32::p.kept) (operandUses ws) nd (by
    intro k hk
    have code := ExactPorts.class_slots (coords p k) ((show (finList 32).Nodup by decide).sublist List.filter_sublist)
      ws span (fun slot => selects p slot == k) (by
        intro v hv j hj he
        simp [selects_eq (confSlot v hv) he, coords_mem.mp hj])
    by_cases aux : k = 32
    · simp only [portDemand,aux,if_pos rfl]
      split at code
      · rename_i empty
        rw [empty]
        exact Nat.zero_le _
      · split at code <;> omega
    · have hm := (List.mem_cons.mp hk).resolve_left aux
      have nz := coords_ne_zero hm
      simp only [portDemand,aux,ite_false] at *
      by_cases one : (coords p k).length = 1
      · simpa [nz,one,coords_single hm one] using code
      · by_cases s : single p k <;> simp [nz,one,s] at code ⊢ <;> omega)
  have total := coord_partition p.label (32 :: p.kept) (finList 32) nd
    (fun u _ => List.mem_cons.mpr (p.domain u))
  change (List.map (fun k => (coords p k).length) (32 :: p.kept)).sum = _ at total
  simp only [List.map_cons,List.sum_cons,length_finList] at total
  have sum := sum_demand p p.kept notaux
  rw [operandUses_length] at slots
  simp only [List.map_cons,List.sum_cons,portDemand,if_pos rfl] at slots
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
  · simp only [freq,List.length_map]
    change 32 + 4*p.kept.length ≤ _ + (p.kept.filter _).length
    omega

theorem program_code_budget (p : Program) (hv : ValidMatmul4x4 p) :
    let m := p.inputs.zip (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let S := 4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops
    1280 + 16*D ≤ 20*S + 18*ws.length ∧
    (ws.length ≤ 38 → 1285 + 16*D ≤ 20*S + 18*ws.length) := by
  intro m ws D S
  obtain ⟨_,_,_,_,_,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨part,conf,pay⟩ := program_partition p hv
  obtain ⟨freq,nd,hfreq,slots⟩ := partition_code_slots part ws conf (ExactProducts.spans_outputs p hr hc)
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

#print axioms program_code_budget
