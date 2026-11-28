import Matmul4x4.Proofs.ExactProducts
import Matmul4x4.Proofs.CreationCluster

section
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

/-- A missed input remains a pure basis vector. At least four essential products
    use its direction, and each missed input accounts for one missing tier read. -/
private theorem missed_directions_for (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hpos_in : ∀ a ∈ p.inputs, a ≥ 1) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (ws : List (LinVec × LinVec))
    (hsub : ws ⊆ collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∃ ds : List LinVec, ds.Nodup ∧
      (∀ S : Nat, 32 - S ≤ ds.length + traceNonMulQZero S m p.ops) ∧
      ∀ e ∈ ds, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length := by
  classical
  let m := List.zip p.inputs (symbolicInputs 4)
  let miss (a : Nat) := decide (traceNonMulQZHits a m p.ops = 0)
  let missed := p.inputs.filter miss
  let touched := p.inputs.filter (fun a => !(miss a))
  have hpartition : p.inputs.length = missed.length + touched.length :=
    filter_partition_length _ _ _ (fun _ _ => rfl)
  have htnd : NoDup touched := noDup_filter _ hnd_in
  have hbound (s : Nat) : 32 - s ≤ missed.length + traceNonMulQZero s m p.ops := by
    let xs := touched.filter (fun a => decide (a > s))
    have hgt := countGt_ge_sub s touched (fun a ha => hpos_in _ (mem_filter_imp _ ha).1) htnd
    have hcount := filter_gt_len_eq_countGt s touched
    have hsum := sumList_le (fun _ : Nat => 1) (fun a => traceNonMulQZHits a m p.ops) xs (by
      intro a ha
      have ha' : a ∈ touched := (mem_filter_imp _ ha).1
      have hn := (mem_filter_imp _ ha').2
      change (!(decide (traceNonMulQZHits a m p.ops = 0))) = true at hn
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
      omega)
    have hub := sumList_nonMulHits_le s p.ops (noDup_filter _ htnd)
      (fun a (ha : a ∈ xs) => of_decide_eq_true (mem_filter_imp _ ha).2) m
    rw [sumList_const, Nat.one_mul] at hsum
    change xs.length = countGt s touched at hcount
    change sumList (fun a => traceNonMulQZHits a m p.ops) xs ≤ traceNonMulQZero s m p.ops at hub
    omega
  have hidx (a : Nat) (ha : a ∈ p.inputs) : ∃ u : Fin 32, nthDef 0 p.inputs u.val = a := by
    obtain ⟨i, hi, he⟩ := exists_nthDef_of_mem 0 p.inputs ha
    exact ⟨⟨i, hlen_in ▸ hi⟩, he⟩
  let idx (a : Nat) := if ha : a ∈ p.inputs then (hidx a ha).choose else (0 : Fin 32)
  have hget (a : Nat) (ha : a ∈ p.inputs) : nthDef 0 p.inputs (idx a).val = a := by
    simp only [idx, dite_eq_left ha]
    exact (hidx a ha).choose_spec
  let dir (a : Nat) := unitVec (idx a)
  let ds := missed.map dir
  refine ⟨ds, ?_, ?_, ?_⟩
  · apply nodup_map_on dir missed (noDup_filter _ hnd_in)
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
    have hzero : traceNonMulQZHits a m p.ops = 0 := of_decide_eq_true (mem_filter_imp _ ha).2
    have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
      fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
    have hpure := pure_init p.inputs hlen_in (idx a)
    rw [hget a ha'] at hpure
    have hshare := essential_shares (idx a) a p.ops p.outputs hrun hvd hpure hzero
    have hfour := wedges_filter_hasU_ge_4 (idx a) ws hspan
    apply Nat.le_trans hfour
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun w hw hh => decide_eq_true (hshare w (hsub hw) hh))


theorem missed_directions_exact (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hpos_in : ∀ a ∈ p.inputs, a ≥ 1) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ ds : List LinVec, ds.Nodup ∧
      (∀ S : Nat, 32 - S ≤ ds.length + traceNonMulQZero S m p.ops) ∧
      ∀ e ∈ ds, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length := by
  exact missed_directions_for p hlen_in hpos_in hnd_in hrun _
    (ExactProducts.sublist p.ops _ p.outputs).subset (ExactProducts.spans_outputs p hrun hcol)


end Matmul4x4.Proofs.UntouchedRank
end

section
namespace Matmul4x4.Proofs.DistinctOperandList

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole

def operandList : List (LinVec × LinVec) → List LinVec
  | [] => []
  | w :: ws => w.1 :: w.2 :: operandList ws

theorem operandList_length (ws : List (LinVec × LinVec)) :
    (operandList ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [operandList, ih, Nat.mul_add]

theorem operandList_subset (ws : List (LinVec × LinVec)) (xs : List LinVec)
    (h : ∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) : ∀ v ∈ operandList ws, v ∈ xs := by
  induction ws with
  | nil => simp [operandList]
  | cons w ws ih =>
    intro v hv
    simp only [operandList, List.mem_cons] at hv
    rcases hv with rfl | rfl | ht
    · exact (h w (List.Mem.head _)).1
    · exact (h w (List.Mem.head _)).2
    · exact ih (fun w' hw => h w' (List.Mem.tail _ hw)) v ht

private noncomputable def shares (e : LinVec) (w : LinVec × LinVec) : Bool :=
  @decide (w.1 = e ∨ w.2 = e) (Classical.propDecidable _)

private theorem shares_iff (e : LinVec) (w : LinVec × LinVec) :
    shares e w = true ↔ w.1 = e ∨ w.2 = e := by
  classical
  exact @decide_eq_true_iff (w.1 = e ∨ w.2 = e) (Classical.propDecidable _)

private theorem has_operand (e : LinVec) (ws : List (LinVec × LinVec)) (he : e ∈ operandList ws) :
    1 ≤ (ws.filter (shares e)).length := by
  induction ws with
  | nil => simp [operandList] at he
  | cons w ws ih =>
    simp only [operandList, List.mem_cons] at he
    by_cases hh : shares e w = true
    · simp [hh]
    · simp only [List.filter_cons, hh, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rcases he with h | h | h
      · exact False.elim (hh ((shares_iff e w).2 (Or.inl h.symm)))
      · exact False.elim (hh ((shares_iff e w).2 (Or.inr h.symm)))
      · exact h

private theorem nodup_of_le_one (ws : List (LinVec × LinVec))
    (hnz : ∀ w ∈ ws, wedge w.1 w.2 ≠ qZero)
    (hcount : ∀ e, (ws.filter (shares e)).length ≤ 1) : NoDup (operandList ws) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    have hex (e : LinVec) (hs : shares e w = true) : e ∉ operandList ws := by
      intro he
      have h := hcount e
      have h' := has_operand e ws he
      simp only [List.filter_cons, hs, ↓reduceIte, List.length_cons] at h
      omega
    have h1 := hex w.1 ((shares_iff _ _).2 (Or.inl rfl))
    have h2 := hex w.2 ((shares_iff _ _).2 (Or.inr rfl))
    have h12 : w.1 ≠ w.2 := by
      intro hh
      exact hnz w (List.Mem.head _) (by rw [hh, wedge_self])
    refine ⟨?_, h2, ih (fun w' h => hnz w' (List.Mem.tail _ h)) ?_⟩
    · simpa [List.mem_cons] using And.intro h12 h1
    · intro e
      have h := hcount e
      cases hs : shares e w <;> simp only [List.filter_cons, hs, ↓reduceIte, List.length_cons, Bool.false_eq_true] at h <;> omega

theorem noDup_operands_30 (ws : List (LinVec × LinVec)) (hlen : ws.length = 30)
    (hnz : ∀ w ∈ ws, wedge w.1 w.2 ≠ qZero)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    NoDup (operandList ws) := by
  apply nodup_of_le_one ws hnz
  intro e
  have h := UntouchedRank.outside_shared_ge_29 e (shares e) ws
    (fun w _ hw => (shares_iff e w).1 hw) hspan
  omega

open Matmul4x4.Spec Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

theorem valid_noDup_operands_30 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hlen : (collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length = 30)
    (hnz : ∀ w ∈ collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, wedge w.1 w.2 ≠ qZero) :
    NoDup (operandList (collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs)) := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hvd : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  apply noDup_operands_30 _ hlen hnz
  have hsp := essMulWedges_span_outputs p.ops initMem finalMem 0 opsCost p.outputs [] hrun hvd
    (fun a _ v hm => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact inSpan_zero quadXorMod [])
  simp only [List.nil_append] at hsp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  intro i j
  let idx := 4 * i.val + j.val
  have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
  rw [← qOfPoly_expected i j]
  exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ (hnth_out idx hidx)

end Matmul4x4.Proofs.DistinctOperandList
end
