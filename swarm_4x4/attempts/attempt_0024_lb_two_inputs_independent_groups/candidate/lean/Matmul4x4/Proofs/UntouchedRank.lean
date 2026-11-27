import Matmul4x4.Proofs.CreationCluster

namespace Matmul4x4.Proofs.UntouchedRank

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.CreationCluster

/-- The portions of a masked sum which share one operand can be merged into one wedge. -/
private def tagged (select : LinVec × LinVec → Bool) (p : LinVec × LinVec) : QuadForm × Nat :=
  (wedge p.1 p.2, if select p then 0 else 2)

private theorem wedge_symm (x y : LinVec) : wedge x y = wedge y x := by
  funext a b
  unfold wedge
  rw [Bool.and_comm (x a) _, Bool.and_comm (x b) _, bxor_comm]

private theorem wedge_sum (e x y : LinVec) : qAdd (wedge e x) (wedge e y) = wedge e (vAdd x y) := by
  funext a b
  unfold qAdd wedge vAdd
  cases e a <;> cases e b <;> cases x a <;> cases x b <;> cases y a <;> cases y b <;> decide

private theorem regroup (a b c : QuadForm) : qAdd a (qAdd b c) = qAdd b (qAdd a c) := by
  change quadXorMod.add _ (quadXorMod.add _ _) = _
  rw [← quadXorMod.add_assoc, quadXorMod.add_comm a b, quadXorMod.add_assoc]
  rfl

private theorem merge_shared (e : LinVec) (select : LinVec × LinVec → Bool) (ws : List (LinVec × LinVec))
    (hshared : ∀ w ∈ ws, select w = true → w.1 = e ∨ w.2 = e)
    (mask : Nat) :
    ∃ v q, comb quadXorMod ((ws.map (tagged select)).map Prod.fst) mask =
             qAdd (wedge e v) q ∧ ImDimLe q (maskWeightedSum (ws.map (tagged select)) mask) := by
  induction ws generalizing mask with
  | nil =>
    exact ⟨e, qZero, by rw [wedge_self]; rfl, imDimLe_zero⟩
  | cons w ws ih =>
    obtain ⟨v, q, hc, hd⟩ := ih (fun w' hw => hshared w' (List.Mem.tail _ hw)) (mask / 2)
    simp only [List.map_cons, comb, tagged, maskWeightedSum_cons]
    by_cases hbit : (mask % 2 == 1) = true
    · rw [if_pos hbit, if_pos hbit, hc]
      by_cases hw : select w = true
      · rw [if_pos hw, Nat.zero_add]
        obtain ⟨y, hy⟩ : ∃ y, wedge w.1 w.2 = wedge e y := by
          rcases hshared w (List.Mem.head _) hw with h | h
          · exact ⟨w.2, by rw [h]⟩
          · exact ⟨w.1, by rw [h, wedge_symm]⟩
        refine ⟨vAdd y v, q, ?_, hd⟩
        change qAdd (wedge w.1 w.2) (qAdd (wedge e v) q) = _
        have ha (x y z : QuadForm) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := quadXorMod.add_assoc _ _ _
        rw [hy, ← ha, wedge_sum]
      · rw [if_neg hw]
        exact ⟨v, qAdd (wedge w.1 w.2) q, regroup _ _ _, imDimLe_add (imDimLe_wedge _ _) hd⟩
    · rw [if_neg hbit, if_neg hbit, Nat.zero_add]
      exact ⟨v, q, hc, hd⟩

private theorem tagged_weight (select : LinVec × LinVec → Bool) (ws : List (LinVec × LinVec)) :
    sumList Prod.snd (ws.map (tagged select)) + 2 * (ws.filter select).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases hw : select w <;> simp [tagged, hw, List.filter_cons] at * <;> omega

/-- After removing any group of products with a common operand,
    the remaining products still contain at least 29 essential wedges. -/
theorem outside_shared_ge_29 (e : LinVec) (select : LinVec × LinVec → Bool) (ws : List (LinVec × LinVec))
    (hshared : ∀ w ∈ ws, select w = true → w.1 = e ∨ w.2 = e)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    29 + (ws.filter select).length ≤ ws.length := by
  let gs := ws.map (tagged select)
  have hsp : ∀ i j : Fin 4, InSpan quadXorMod (gs.map Prod.fst) (cOut i j) := by
    simpa [gs, List.map_map, Function.comp_def, tagged] using hspan
  have hp := weighted_plotkin_f16_allowance gs 2 (by
    intro mask
    obtain ⟨v, q, hc, hd⟩ := merge_shared e select ws hshared mask
    rw [hc, Nat.add_comm]
    exact imDimLe_add (imDimLe_wedge _ _) hd) hsp
  have hw := tagged_weight select ws
  dsimp only [gs] at hp
  omega

theorem shared_rank (u : Fin 32) (ws : List (LinVec × LinVec))
    (hshared : ∀ w ∈ ws, hasU u w = true → w.1 = unitVec u ∨ w.2 = unitVec u)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    33 ≤ ws.length := by
  have h := outside_shared_ge_29 (unitVec u) (hasU u) ws hshared hspan
  have h4 := wedges_filter_hasU_ge_4 u ws hspan
  omega

private theorem merged_form {e : LinVec} {w : LinVec × LinVec} (h : w.1 = e ∨ w.2 = e) :
    ∃ y, wedge w.1 w.2 = wedge e y := by
  rcases h with h | h
  · exact ⟨_, by rw [h]⟩
  · exact ⟨_, by rw [h, wedge_symm]⟩

private theorem merge_two (e f : LinVec) (a b : LinVec × LinVec → Bool)
    (ws : List (LinVec × LinVec))
    (ha : ∀ w ∈ ws, a w = true → w.1 = e ∨ w.2 = e)
    (hb : ∀ w ∈ ws, b w = true → w.1 = f ∨ w.2 = f) (mask : Nat) :
    ∃ x y q, comb quadXorMod ((ws.map (tagged (fun w => a w || b w))).map Prod.fst) mask =
        qAdd (wedge e x) (qAdd (wedge f y) q) ∧
        ImDimLe q (maskWeightedSum (ws.map (tagged (fun w => a w || b w))) mask) := by
  have assoc (x y z : QuadForm) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := quadXorMod.add_assoc _ _ _
  induction ws generalizing mask with
  | nil => exact ⟨e, f, qZero, by rw [wedge_self, wedge_self]; rfl, imDimLe_zero⟩
  | cons w ws ih =>
    obtain ⟨x, y, q, hc, hd⟩ := ih (fun v hv => ha v (List.Mem.tail _ hv))
      (fun v hv => hb v (List.Mem.tail _ hv)) (mask/2)
    simp only [List.map_cons, comb, tagged, maskWeightedSum_cons]
    by_cases hbit : (mask % 2 == 1) = true
    · rw [if_pos hbit, if_pos hbit, hc]
      by_cases haw : a w = true
      · obtain ⟨z, hz⟩ := merged_form (ha w (List.Mem.head _) haw)
        simp only [haw, Bool.true_or, if_true, Nat.zero_add]
        refine ⟨vAdd z x, y, q, ?_, hd⟩
        change qAdd (wedge w.1 w.2) _ = _
        rw [hz, ← assoc, wedge_sum]
      · by_cases hbw : b w = true
        · obtain ⟨z, hz⟩ := merged_form (hb w (List.Mem.head _) hbw)
          simp only [hbw, Bool.or_true, if_true, Nat.zero_add]
          refine ⟨x, vAdd z y, q, ?_, hd⟩
          change qAdd (wedge w.1 w.2) _ = _
          rw [hz, regroup (wedge f z) (wedge e x), ← assoc (wedge f z) (wedge f y), wedge_sum]
        · have hf : (a w || b w) = false := by simp_all
          simp only [hf, Bool.false_eq_true, if_false]
          refine ⟨x, y, qAdd (wedge w.1 w.2) q, ?_, imDimLe_add (imDimLe_wedge _ _) hd⟩
          change qAdd (wedge w.1 w.2) _ = _
          rw [regroup (wedge w.1 w.2) (wedge e x), regroup (wedge w.1 w.2) (wedge f y)]
    · rw [if_neg hbit, if_neg hbit, Nat.zero_add]
      exact ⟨x, y, q, hc, hd⟩

private theorem outside_two_ge_27 (e f : LinVec) (a b : LinVec × LinVec → Bool)
    (ws : List (LinVec × LinVec))
    (ha : ∀ w ∈ ws, a w = true → w.1 = e ∨ w.2 = e)
    (hb : ∀ w ∈ ws, b w = true → w.1 = f ∨ w.2 = f)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    27 + (ws.filter (fun w => a w || b w)).length ≤ ws.length := by
  let gs := ws.map (tagged (fun w => a w || b w))
  have hsp : ∀ i j : Fin 4, InSpan quadXorMod (gs.map Prod.fst) (cOut i j) := by
    simpa [gs, List.map_map, Function.comp_def, tagged] using hspan
  have hp := weighted_plotkin_f16_allowance gs 4 (by
    intro mask
    obtain ⟨x, y, q, hc, hd⟩ := merge_two e f a b ws ha hb mask
    rw [hc]
    have h := imDimLe_add (imDimLe_wedge e x) (imDimLe_add (imDimLe_wedge f y) hd)
    exact imDimLe_mono (by dsimp only [gs]; omega) h) hsp
  have hw := tagged_weight (fun w => a w || b w) ws
  dsimp only [gs] at hp
  omega

private theorem count_union {α : Type} (a b : α → Bool) (ws : List α) :
    (ws.filter a).length + (ws.filter b).length =
      (ws.filter (fun w => a w && b w)).length + (ws.filter (fun w => a w || b w)).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases ha : a w <;> cases hb : b w <;> simp [ha, hb, List.filter_cons] at * <;> omega

/-- Two distinct untouched input directions force at least 34 essential products. -/
theorem two_shared_rank (u v : Fin 32) (huv : u ≠ v) (ws : List (LinVec × LinVec))
    (hu : ∀ w ∈ ws, hasU u w = true → w.1 = unitVec u ∨ w.2 = unitVec u)
    (hv : ∀ w ∈ ws, hasU v w = true → w.1 = unitVec v ∨ w.2 = unitVec v)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    34 ≤ ws.length := by
  let both := fun w => hasU u w && hasU v w
  by_cases h : (ws.filter both).length ≤ 1
  · have hu4 := wedges_filter_hasU_ge_4 u ws hspan
    have hv4 := wedges_filter_hasU_ge_4 v ws hspan
    have hcount := count_union (hasU u) (hasU v) ws
    have hout := outside_two_ge_27 _ _ _ _ ws hu hv hspan
    dsimp only [both] at h
    omega
  · let cut := ws.filter (fun w => !(both w))
    let pivot := (unitVec u, unitVec v)
    let short := pivot :: cut
    have hne : unitVec u ≠ unitVec v := by
      intro h
      have hh := congrFun h u
      simp [unitVec, huv] at hh
    have hcommon : ∀ w ∈ ws, both w = true → wedge w.1 w.2 = wedge pivot.1 pivot.2 := by
      intro w hm htag
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp htag
      rcases hu w hm a with he | he <;> rcases hv w hm b with hf | hf
      · exact False.elim (hne (he.symm.trans hf))
      · rw [he,hf]
      · change wedge w.1 w.2 = wedge (unitVec u) (unitVec v)
        rw [he,hf,wedge_symm]
      · exact False.elim (hne (he.symm.trans hf))
    have hshort : ∀ i j : Fin 4, InSpan quadXorMod (short.map (fun w => wedge w.1 w.2)) (cOut i j) := by
      intro i j
      apply inSpan_mono quadXorMod _ _ (hspan i j)
      intro g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      apply inSpan_mem
      by_cases hh : both w = true
      · rw [hcommon w hw hh]
        exact List.Mem.head _
      · apply List.Mem.tail
        exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp [hh]⟩, rfl⟩
    have h33 := shared_rank u short (by
      intro w hw htag
      rcases List.mem_cons.mp hw with rfl | ht
      · exact Or.inl rfl
      · exact hu w (List.mem_filter.mp ht).1 htag) hshort
    have hlen : (ws.filter both).length + cut.length = ws.length := by
      exact (filter_partition_length both _ ws (fun _ _ => rfl)).symm
    change 33 ≤ cut.length + 1 at h33
    omega

open Classical

private def pureAt (u : Fin 32) (addr : Nat) (mem : Mem) : Prop :=
  ∀ b v, memGet mem b = some v → lOfPoly v u = true →
    b = addr ∧ isQZero v ∧ lOfPoly v = unitVec u

private theorem pure_init (ks : List Nat) (hlen : ks.length = 32) (u : Fin 32) :
    pureAt u (nthDef 0 ks u.val) (List.zip ks (symbolicInputs 4)) := by
  intro b v hm hu
  obtain ⟨hb, hq⟩ := invU_initMem ks hlen u b v hm hu
  refine ⟨hb, hq, ?_⟩
  obtain ⟨idx, hlt, _, hv⟩ := memGet_zip_index (vs := symbolicInputs 4) (by simpa [hlen] using (show (symbolicInputs 4).length = 32 by rfl).symm) hm
  rw [hlen] at hlt
  rw [← hv, lOfPoly_symbolicInputs4 hlt] at hu
  have he : idx = u.val := eq_of_beq hu
  funext j
  rw [← hv, lOfPoly_symbolicInputs4 hlt, he]
  change (u.val == j.val) = (j.val == u.val)
  exact BEq.comm

private theorem pure_step {u : Fin 32} {a_u : Nat} {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hs : stepInst mem cost inst = some (mem', cost'))
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hinv : pureAt u a_u mem)
    (hno_hit : (if isMulInst inst then 0 else addrQZHits a_u mem (instSrcs inst)) = 0) :
    pureAt u a_u mem' := by
  intro b v' hm' hlu'
  by_cases hbd : b = instDst inst
  · subst hbd
    cases inst with
    | copy d s =>
      obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      obtain ⟨hs_eq, hqz, _⟩ := hinv s vs hm hlu'
      have hhit : addrQZHits a_u mem [s] ≥ 1 := by
        dsimp only [addrQZHits, sumList]
        rw [hm]; dsimp only []
        rw [b2n_decide_pos (⟨hs_eq, hqz⟩ : s = a_u ∧ isQZero vs)]
        omega
      change addrQZHits a_u mem [s] = 0 at hno_hit
      omega
    | add d s1 s2 =>
      obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_add_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [lOfPoly_polyAdd] at hlu'
      dsimp only [vAdd] at hlu'
      have hhit : addrQZHits a_u mem [s1, s2] ≥ 1 := by
        dsimp only [addrQZHits, sumList]
        rw [hm1, hm2]; dsimp only []
        by_cases hl1 : lOfPoly v1 u = true
        · obtain ⟨hs1_eq, hqz1, _⟩ := hinv s1 v1 hm1 hl1
          rw [b2n_decide_pos (⟨hs1_eq, hqz1⟩ : s1 = a_u ∧ isQZero v1)]; omega
        · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
          rw [hl1f, false_bxor] at hlu'
          obtain ⟨hs2_eq, hqz2, _⟩ := hinv s2 v2 hm2 hlu'
          rw [b2n_decide_pos (⟨hs2_eq, hqz2⟩ : s2 = a_u ∧ isQZero v2)]; omega
      change addrQZHits a_u mem [s1, s2] = 0 at hno_hit
      omega
    | sub d s1 s2 =>
      obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [lOfPoly_polySub] at hlu'
      dsimp only [vAdd] at hlu'
      have hhit : addrQZHits a_u mem [s1, s2] ≥ 1 := by
        dsimp only [addrQZHits, sumList]
        rw [hm1, hm2]; dsimp only []
        by_cases hl1 : lOfPoly v1 u = true
        · obtain ⟨hs1_eq, hqz1, _⟩ := hinv s1 v1 hm1 hl1
          rw [b2n_decide_pos (⟨hs1_eq, hqz1⟩ : s1 = a_u ∧ isQZero v1)]; omega
        · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
          rw [hl1f, false_bxor] at hlu'
          obtain ⟨hs2_eq, hqz2, _⟩ := hinv s2 v2 hm2 hlu'
          rw [b2n_decide_pos (⟨hs2_eq, hqz2⟩ : s2 = a_u ∧ isQZero v2)]; omega
      change addrQZHits a_u mem [s1, s2] = 0 at hno_hit
      omega
    | mul d s1 s2 =>
      obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      have hlz := (polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm).2.1
      rw [hlz] at hlu'
      cases hlu'
  · rw [stepInst_other_eq hs hbd] at hm'
    exact hinv b v' hm' hlu'

private theorem essential_shares (u : Fin 32) (addr : Nat) (ops : List Inst) :
    ∀ {mem finalMem : Mem} {cost finalCost : Nat} (outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      pureAt u addr mem → traceNonMulQZHits addr mem ops = 0 →
      ∀ w ∈ collectEssMulWedges mem ops outLive, hasU u w = true →
        w.1 = unitVec u ∨ w.2 = unitVec u := by
  induction ops with
  | nil => simp [collectEssMulWedges]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost outLive hrun hvd hinv hzero
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceNonMulQZHits, hs0] at hzero
      have hstep : (if isMulInst inst then 0 else addrQZHits addr mem (instSrcs inst)) = 0 := by omega
      have hr : traceNonMulQZHits addr mem' rest = 0 := by omega
      have iht := ih outLive hrun (stepInst_preserves_validDeg hvd hs) (pure_step hs hvd hinv hstep) hr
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
            · exact Or.inl (hinv _ _ hm1 h1).2.2
            · exact Or.inr (hinv _ _ hm2 h2).2.2
          · exact iht _ htail htag
        · exact iht

/-- Touch every original input with a nonmultiplication read, or pay at least 33
    essential multiplications through the repeated direction of one original operand. -/
theorem input_or_wedge_bound (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hpos_in : ∀ a ∈ p.inputs, a ≥ 1) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    (32 ≤ traceNonMulQZero 0 m p.ops ∧ 31 ≤ traceNonMulQZero 1 m p.ops) ∨
      33 ≤ (collectEssMulWedges m p.ops p.outputs).length := by
  let m := List.zip p.inputs (symbolicInputs 4)
  change (32 ≤ traceNonMulQZero 0 m p.ops ∧ 31 ≤ traceNonMulQZero 1 m p.ops) ∨ _
  by_cases hall : ∀ a ∈ p.inputs, 1 ≤ traceNonMulQZHits a m p.ops
  · left
    have hcnt (s : Nat) : 32 - s ≤ traceNonMulQZero s m p.ops := by
      let xs := p.inputs.filter (fun a => decide (a > s))
      have hl := countGt_ge_sub s p.inputs hpos_in hnd_in
      have hf := filter_gt_len_eq_countGt s p.inputs
      have hsum := sumList_le (fun _ : Nat => 1) (fun a => traceNonMulQZHits a m p.ops) xs
        (fun a ha => hall a (mem_filter_imp _ ha).1)
      rw [sumList_const] at hsum
      have hup := sumList_nonMulHits_le s p.ops (noDup_filter _ hnd_in)
        (fun a (ha : a ∈ xs) => of_decide_eq_true (mem_filter_imp _ ha).2) m
      dsimp only [xs] at *
      omega
    exact ⟨hcnt 0, hcnt 1⟩
  · right
    obtain ⟨a, ha, hzero⟩ : ∃ a ∈ p.inputs, traceNonMulQZHits a m p.ops = 0 := by
      apply Classical.byContradiction
      intro hn
      apply hall
      intro x hx
      by_cases hh : traceNonMulQZHits x m p.ops = 0
      · exact False.elim (hn ⟨x, hx, hh⟩)
      · omega
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs ha
    rw [hlen_in] at hidx
    let u : Fin 32 := ⟨idx, hidx⟩
    have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
      fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
    have hshared := essential_shares u _ p.ops p.outputs hrun hvd (pure_init p.inputs hlen_in u) hzero
    apply shared_rank u _ hshared
    have hsp := essMulWedges_span_outputs p.ops m finalMem 0 opsCost p.outputs [] hrun hvd
      (fun a _ v hm => by
        rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
        exact inSpan_zero quadXorMod [])
    simp only [List.nil_append] at hsp
    obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
    rw [expectedMatmulOutputs4_len] at hlen_out
    intro i j
    let pos := 4 * i.val + j.val
    have hp : pos < p.outputs.length := by rw [hlen_out]; omega
    rw [← qOfPoly_expected i j]
    exact hsp (nthDef 0 p.outputs pos) (nthDef_mem 0 p.outputs pos hp) _ (hnth_out pos hp)

/-- At each threshold, at least 31 distinct input addresses need a nonmultiplication read,
    unless two untouched directions raise the essential multiplication count to 34. -/
theorem two_input_or_wedge_bound (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hpos_in : ∀ a ∈ p.inputs, a ≥ 1) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    (∀ s : Nat, 31 - s ≤ traceNonMulQZero s m p.ops) ∨
      34 ≤ (collectEssMulWedges m p.ops p.outputs).length := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let hit := fun a => decide (0 < traceNonMulQZHits a m p.ops)
  let touched := p.inputs.filter hit
  let missed := p.inputs.filter (fun a => !(hit a))
  have part : p.inputs.length = touched.length + missed.length :=
    filter_partition_length hit _ p.inputs (fun _ _ => rfl)
  change (∀ s : Nat, 31 - s ≤ traceNonMulQZero s m p.ops) ∨ _
  by_cases ht : 31 ≤ touched.length
  · left
    intro s
    let xs := touched.filter (fun a => decide (a > s))
    have hnd := noDup_filter hit hnd_in
    have hcnt := countGt_ge_sub s touched (fun a ha => hpos_in a (List.mem_filter.mp ha).1) hnd
    have hf := filter_gt_len_eq_countGt s touched
    have hsum := sumList_le (fun _ : Nat => 1) (fun a => traceNonMulQZHits a m p.ops) xs
      (fun _ ha => of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2)
    rw [sumList_const] at hsum
    have hup := sumList_nonMulHits_le s p.ops (noDup_filter _ hnd)
      (fun a (ha : a ∈ xs) => of_decide_eq_true (mem_filter_imp _ ha).2) m
    dsimp only [xs, touched] at *
    omega
  · right
    have h2 : 2 ≤ missed.length := by omega
    have hnd : NoDup missed := noDup_filter _ hnd_in
    have hmiss (a : Nat) (ha : a ∈ missed) : a ∈ p.inputs ∧ traceNonMulQZHits a m p.ops = 0 := by
      obtain ⟨hm, hhit⟩ := List.mem_filter.mp ha
      exact ⟨hm, by simpa [hit] using hhit⟩
    generalize he : missed = ls at h2 hnd
    cases ls with
    | nil => simp at h2
    | cons a rest =>
      cases rest with
      | nil => simp at h2
      | cons b rest =>
        obtain ⟨ham, haz⟩ := hmiss a (he ▸ List.Mem.head _)
        obtain ⟨hbm, hbz⟩ := hmiss b (he ▸ List.Mem.tail _ (List.Mem.head _))
        have hab : a ≠ b := fun hh => hnd.1 (hh ▸ List.Mem.head _)
        obtain ⟨i, hi, hai⟩ := exists_nthDef_of_mem 0 p.inputs ham
        obtain ⟨j, hj, hbj⟩ := exists_nthDef_of_mem 0 p.inputs hbm
        rw [hlen_in] at hi hj
        let u : Fin 32 := ⟨i, hi⟩
        let v : Fin 32 := ⟨j, hj⟩
        have huv : u ≠ v := by
          intro hh
          have hij : i = j := congrArg Fin.val hh
          apply hab
          rw [← hai, ← hbj, hij]
        have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
          fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
        rw [← hai] at haz
        rw [← hbj] at hbz
        have hu := essential_shares u _ p.ops p.outputs hrun hvd (pure_init p.inputs hlen_in u) haz
        have hv := essential_shares v _ p.ops p.outputs hrun hvd (pure_init p.inputs hlen_in v) hbz
        apply two_shared_rank u v huv _ hu hv
        have hsp := essMulWedges_span_outputs p.ops m finalMem 0 opsCost p.outputs [] hrun hvd
          (fun a _ v hm => by
            rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
            exact inSpan_zero quadXorMod [])
        simp only [List.nil_append] at hsp
        obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
        rw [expectedMatmulOutputs4_len] at hlen_out
        intro k l
        let pos := 4 * k.val + l.val
        have hp : pos < p.outputs.length := by rw [hlen_out]; omega
        rw [← qOfPoly_expected k l]
        exact hsp (nthDef 0 p.outputs pos) (nthDef_mem 0 p.outputs pos hp) _ (hnth_out pos hp)

end Matmul4x4.Proofs.UntouchedRank
