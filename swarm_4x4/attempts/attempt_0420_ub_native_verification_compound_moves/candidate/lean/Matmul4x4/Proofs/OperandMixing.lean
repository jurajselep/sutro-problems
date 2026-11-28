import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.OperandMixing

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

private def PureUnit (u : Fin 32) (m : Mem) : Prop :=
  ∀ a v, memGet m a = some v → lOfPoly v u = true →
    isQZero v ∧ lOfPoly v = unitVec u

private def Known (S : Nat) (ks : List LinVec) (m : Mem) : Prop :=
  ∀ a v, memGet m a = some v → 0 < a → a ≤ S → isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks

private def Seen (seen : List QuadForm) (m : Mem) : Prop :=
  ∀ a v, memGet m a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen

private theorem written {P : Poly → Prop} {m : Mem} {d : Nat} {v : Poly}
    (old : ∀ a w, memGet m a = some w → P w) (new : P v) :
    ∀ a w, memGet (memSet m d v) a = some w → P w := by
  intro a w hw
  by_cases h : a = d
  · subst a
    simp only [memGet_memSet_eq, Option.some.injEq] at hw
    exact hw ▸ new
  · exact old a w (by rwa [memGet_memSet_ne _ _ h] at hw)

private noncomputable def arrival (S d : Nat) (v : Poly) : List LinVec :=
  if 0 < d ∧ d ≤ S ∧ isQZero v then [lOfPoly v] else []

private theorem arrival_len (S d : Nat) (v : Poly) : (arrival S d v).length ≤ 1 := by
  unfold arrival
  split <;> simp

private theorem known_write {S d : Nat} {m : Mem} {v : Poly} {ks : List LinVec}
    (h : Known S ks m) : Known S (arrival S d v ++ ks) (memSet m d v) := by
  intro a w hm hp hl hz hne
  by_cases he : a = d
  · subst a
    simp only [memGet_memSet_eq, Option.some.injEq] at hm
    subst w
    simp [arrival, hp, hl, hz]
  · exact List.mem_append_right _ (h a w (by rwa [memGet_memSet_ne _ _ he] at hm) hp hl hz hne)

private theorem inst_reads_pair (s t : Nat) (hs : 0 < s) (ht : 0 < t) :
    countGt 0 [s,t] = 2 := by
  simp [countGt, sumList, hs, ht]

private def outside (S a : Nat) (v : Poly) : List LinVec :=
  if S < a then [lOfPoly v] else []

private theorem outside_mem {S a : Nat} {v : Poly} {m : Mem} {ks : List LinVec}
    (h : Known S ks m) (hm : memGet m a = some v) (hp : 0 < a) (hz : isQZero v) (hne : lOfPoly v ≠ vZero) :
    lOfPoly v ∈ outside S a v ∨ lOfPoly v ∈ ks := by
  by_cases he : S < a
  · exact Or.inl (by simp [outside, he])
  · exact Or.inr (h a v hm hp (by omega) hz hne)

private theorem outside_pair {S s t : Nat} {v w : Poly} {m : Mem}
    (hs : memGet m s = some v) (ht : memGet m t = some w) (hv : isQZero v) (hw : isQZero w) :
    (outside S s v ++ outside S t w).length = readPredCount isQZero S m [s,t] := by
  by_cases h₁ : S < s <;> by_cases h₂ : S < t <;>
    simp [outside, readPredCount, sumList, hs, ht, hv, hw, h₁, h₂, b2n]

private theorem pure_mul {m : Mem} {d : Nat} {v : Poly} {u : Fin 32}
    (h : PureUnit u m) (hv : lOfPoly v = vZero) : PureUnit u (memSet m d v) :=
  written h (by simp [hv, vZero])

private theorem pure_add {m : Mem} {d : Nat} {v w z : Poly} {u : Fin 32}
    (h : PureUnit u m) (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hv : lOfPoly v u = false) (hw : lOfPoly w u = false) :
    PureUnit u (memSet m d z) :=
  written h (by simp [hl, vAdd, hv, hw, bxor])

private theorem fresh_no_bit {m : Mem} {v w z : Poly} {s t : Nat} {u : Fin 32}
    (seen : List QuadForm) (hs : Seen seen m) (hu : PureUnit u m)
    (hv : memGet m s = some v) (hw : memGet m t = some w)
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hf : isH3 (qOfPoly z) ∧ qOfPoly z ∉ seen) :
    lOfPoly v u = false ∧ lOfPoly w u = false := by
  constructor
  · cases h : lOfPoly v u
    · rfl
    · have he : qOfPoly z = qOfPoly w := by
        rw [hq, show qOfPoly v = qZero from (hu s v hv h).1]
        funext a b
        exact false_bxor _
      exact False.elim (hf.2 (he ▸ hs t w hw (he ▸ hf.1)))
  · cases h : lOfPoly w u
    · rfl
    · have he : qOfPoly z = qOfPoly v := by
        rw [hq, show qOfPoly w = qZero from (hu t w hw h).1]
        funext a b
        exact bxor_false _
      exact False.elim (hf.2 (he ▸ hs s v hv (he ▸ hf.1)))

private theorem init_unit (inputs : List Nat) (hlen : inputs.length = 32) (u : Fin 32) :
    PureUnit u (List.zip inputs (symbolicInputs 4)) := by
  intro a v hm hbit
  obtain ⟨_, hq⟩ := invU_initMem inputs hlen u a v hm hbit
  refine ⟨hq, ?_⟩
  obtain ⟨i, hi, _, hv⟩ := memGet_zip_index (vs := symbolicInputs 4)
    (by rw [hlen]; rfl) hm
  rw [hlen] at hi
  rw [← hv, lOfPoly_symbolicInputs4 hi] at hbit
  have he : i = u.val := eq_of_beq hbit
  funext j
  rw [← hv, lOfPoly_symbolicInputs4 hi, he]
  change (u.val == j.val) = (j.val == u.val)
  exact BEq.comm

private theorem missing_bit {u : Fin 32} {v : LinVec} (h : v u = true → v = unitVec u)
    (hne : unitVec u ≠ v) : v u = false := by
  cases he : v u
  · rfl
  · exact False.elim (hne (h he).symm)

private theorem scan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (seen : List QuadForm) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known S cheap m → Seen seen m →
      ∃ cover touches : List LinVec, cheap ⊆ cover ∧
        (∀ w ∈ collectEssMulWedges m ops out, w.1 ∈ cover ∧ w.2 ∈ cover) ∧
        (∀ u : Fin 32, unitVec u ∉ touches → PureUnit u m →
          ∀ w ∈ collectEssMulWedges m ops out, hasU u w = true →
            w.1 = unitVec u ∨ w.2 = unitVec u) ∧
        4 * ((collectEssMulWedges m ops out).length + (buildCreations m seen ops).length) +
          2 * cover.length + touches.length ≤
          2 * (sumList (fun i => countGt 0 (instSrcs i)) ops + traceMulQZero S m ops + cheap.length) := by
  induction ops with
  | nil =>
    intro m f c cf out seen cheap _ _ _ _
    exact ⟨cheap, [], fun _ h => h, by simp [collectEssMulWedges],
      by simp [collectEssMulWedges], by simp [collectEssMulWedges, buildCreations, sumList, traceMulQZero]⟩
  | cons inst rest ih =>
    intro m f c cf out seen cheap hr hvd hk hs
    unfold runOps at hr
    cases hstep : stepInst m c inst with
    | none => rw [hstep] at hr; cases hr
    | some mc =>
      obtain ⟨m', c'⟩ := mc
      rw [hstep] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hstep
      have hvd' := stepInst_preserves_validDeg hvd hstep
      have hsrc := (stepInst_srcs_pos hstep).2
      cases inst with
      | copy d s =>
        have hp := (hsrc s (by simp [instSrcs])).1
        have hreads : countGt 0 (instSrcs (.copy d s)) = 1 := by simp [instSrcs, countGt, sumList, show 0 < s from hp]
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hstep
        obtain ⟨cover, touches, hsub, hcov, hunit, hcost⟩ :=
          ih out seen _ hr hvd' (known_write hk) (written hs (hs s v hm))
        refine ⟨cover, touches, fun _ h => hsub (List.mem_append_right _ h), ?_, ?_, ?_⟩
        · simpa only [collectEssMulWedges, hs0] using hcov
        · intro u hu hpure
          simpa only [collectEssMulWedges, hs0] using hunit u hu (written hpure (hpure s v hm))
        · have hl := arrival_len S d v
          simp only [List.length_append] at hcost
          simp only [collectEssMulWedges, buildCreations, traceMulQZero, isMulInst, hs0,
            sumList_cons, hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
          omega
      | mul d s t =>
        have hps := (hsrc s (by simp [instSrcs])).1
        have hpt := (hsrc t (by simp [instSrcs])).1
        have hreads : countGt 0 (instSrcs (.mul d s t)) = 2 := inst_reads_pair s t hps hpt
        obtain ⟨v, w, z, hm, hn, hz, rfl⟩ := stepInst_mul_inv hstep
        obtain ⟨_, hl, hq, hqz⟩ := polyMulChecked_props (hvd s v hm) (hvd t w hn) hz
        have hinit : Known S cheap (memSet m d z) := by
          intro a p ha hp hle hzero hne
          by_cases he : a = d
          · subst a
            simp only [memGet_memSet_eq, Option.some.injEq] at ha
            subst p
            exact False.elim (hne hl)
          · exact hk a p (by rwa [memGet_memSet_ne _ _ he] at ha) hp hle hzero hne
        obtain ⟨cover, touches, hsub, hcov, hunit, hcost⟩ :=
          ih out seen _ hr hvd' hinit (written hs (by
            intro hh
            exact False.elim (hh (by rw [hq]; exact imDimLe_wedge _ _))))
        simp only [collectEssMulWedges, buildCreations, traceMulQZero, isMulInst, hs0,
          hm, hn, memGet_memSet_eq, sumList_cons, hreads, ite_true]
        split
        · rename_i he
          have hne := (of_decide_eq_true he).2
          obtain ⟨hv, hw⟩ := hqz hne
          have hnv : lOfPoly v ≠ vZero := by
            intro hh
            apply hne
            rw [hq, hh]
            funext i j
            simp [wedge, vZero, qZero, bxor]
          have hnw : lOfPoly w ≠ vZero := by
            intro hh
            apply hne
            rw [hq, hh]
            funext i j
            simp [wedge, vZero, qZero, bxor]
          let extra := outside S s v ++ outside S t w
          have hel : extra.length = readPredCount isQZero S m (instSrcs (.mul d s t)) :=
            outside_pair hm hn hv hw
          have hv' : lOfPoly v ∈ extra ++ cover := by
            rcases outside_mem hk hm hps hv hnv with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact List.mem_append_right _ (hsub h)
          have hw' : lOfPoly w ∈ extra ++ cover := by
            rcases outside_mem hk hn hpt hw hnw with h | h
            · exact List.mem_append_left _ (List.mem_append_right _ h)
            · exact List.mem_append_right _ (hsub h)
          refine ⟨extra ++ cover, touches, fun _ h => List.mem_append_right _ (hsub h), ?_, ?_, ?_⟩
          · intro e hh
            rcases List.mem_cons.mp hh with rfl | hh
            · exact ⟨hv', hw'⟩
            · exact ⟨List.mem_append_right _ (hcov e hh).1, List.mem_append_right _ (hcov e hh).2⟩
          · intro u hu hpure e hh hbit
            rcases List.mem_cons.mp hh with rfl | hh
            · change (lOfPoly v u || lOfPoly w u) = true at hbit
              rcases Bool.or_eq_true_iff.mp hbit with h | h
              · exact Or.inl (hpure s v hm h).2
              · exact Or.inr (hpure t w hn h).2
            · exact hunit u hu (pure_mul hpure hl) e hh hbit
          · simp only [List.length_cons, List.length_append, hel]
            omega
        · exact ⟨cover, touches, hsub, hcov, fun u hu hp => hunit u hu (pure_mul hp hl), by omega⟩
      | add d s t | sub d s t =>
        have hps := (hsrc s (by simp [instSrcs])).1
        have hpt := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v, w, hm, hn, rfl⟩ := by
          first | exact stepInst_add_inv hstep | exact stepInst_sub_inv hstep
        first
        | let z := polyAdd v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        | let z := polySub v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        have hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w) := by
          first | exact lOfPoly_polyAdd v w | exact lOfPoly_polySub v w
        have hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w) := by
          first | exact qOfPoly_polyAdd v w | exact qOfPoly_polySub v w
        change runOps (memSet m d z) c' rest = some (f,cf) at hr
        change ∀ a v, memGet (memSet m d z) a = some v → ValidDeg v at hvd'
        have hreads := inst_reads_pair s t hps hpt
        simp only [collectEssMulWedges, buildCreations, traceMulQZero, isMulInst, hs0,
          hm, hn, memGet_memSet_eq, sumList_cons, instSrcs, hreads,
          Bool.false_eq_true, ite_false, Nat.zero_add]
        change ∃ cover touches : List LinVec, cheap ⊆ cover ∧ _ ∧ _ ∧
          4 * ((collectEssMulWedges (memSet m d z) rest out).length +
            (if decide (isH3 (qOfPoly z) ∧ qOfPoly z ∉ seen)
              then { q := qOfPoly z, q1 := qOfPoly v, q2 := qOfPoly w } ::
                  buildCreations (memSet m d z) (seen ++ [qOfPoly z]) rest
              else buildCreations (memSet m d z) seen rest).length) + 2 * cover.length + touches.length ≤
            2 * (2 + sumList (fun i => countGt 0 (instSrcs i)) rest +
              traceMulQZero S (memSet m d z) rest + cheap.length)
        by_cases hf : isH3 (qOfPoly z) ∧ qOfPoly z ∉ seen
        · simp only [decide_eq_true hf, ite_true]
          have hz : ¬ isQZero z := by
            intro h
            exact hf.1 (by rw [show qOfPoly z = qZero from h]; exact imDimLe_mono (by decide) imDimLe_zero)
          have hnil : arrival S d z = [] := by simp [arrival, hz]
          have hk' := known_write (d := d) (v := z) hk
          rw [hnil, List.nil_append] at hk'
          have hs' : Seen (seen ++ [qOfPoly z]) (memSet m d z) :=
            written (fun a v hm hh => List.mem_append_left _ (hs a v hm hh))
              (fun _ => List.mem_append_right _ (List.Mem.head _))
          obtain ⟨cover, touches, hsub, hcov, hunit, hcost⟩ := ih out _ _ hr hvd' hk' hs'
          refine ⟨cover, touches, hsub, hcov, ?_, ?_⟩
          · intro u hu hp
            obtain ⟨hv, hw⟩ := fresh_no_bit seen hs hp hm hn hq hf
            exact hunit u hu (pure_add hp hl hv hw)
          · simp only [List.length_cons]
            omega
        · simp only [decide_eq_false hf, Bool.false_eq_true, ite_false]
          have hs' : Seen seen (memSet m d z) :=
            written hs (fun hh => Classical.byContradiction (fun h => hf ⟨hh,h⟩))
          obtain ⟨cover, touches, hsub, hcov, hunit, hcost⟩ :=
            ih out seen _ hr hvd' (known_write hk) hs'
          refine ⟨cover, lOfPoly v :: lOfPoly w :: touches,
            fun _ h => hsub (List.mem_append_right _ h), hcov, ?_, ?_⟩
          · intro u hu hp
            have hn₁ : unitVec u ≠ lOfPoly v := fun h => hu (h ▸ List.Mem.head _)
            have hn₂ : unitVec u ≠ lOfPoly w := fun h => hu (List.Mem.tail _ (h ▸ List.Mem.head _))
            have htail : unitVec u ∉ touches := fun h => hu (List.Mem.tail _ (List.Mem.tail _ h))
            exact hunit u htail (pure_add hp hl
              (missing_bit (fun h => (hp s v hm h).2) hn₁)
              (missing_bit (fun h => (hp t w hn h).2) hn₂))
          · have hh := arrival_len S d z
            simp only [List.length_append] at hcost
            simp only [List.length_cons]
            omega


private theorem unit_injective {u v : Fin 32} (h : unitVec u = unitVec v) : u = v := by
  have hbit := congrFun h u
  change (u == u) = (u == v) at hbit
  exact eq_of_beq (by simpa using hbit.symm)

private theorem units_nodup {us : List (Fin 32)} (h : us.Nodup) :
    (us.map unitVec).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun hne heq => hne (unit_injective heq))

/-- Both operands of each exact product must come from the cheap operand cover.
    A non-creation addition or subtraction can mix at most two previously unmixed
    input directions, and its single destination adds at most one cheap form.
    A direction surviving without mixing must participate in at least four products. -/
theorem reads (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    544 + 8 * (buildCreations m [] p.ops).length ≤
      4 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hk : Known S cheap m := by
    intro a v hm hp hl _ _
    apply List.mem_map.mpr
    refine ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show a - 1 + 1 = a by omega, hm]
    rfl
  have hs : Seen [] m := by
    intro a v hm hh
    have hz := (initMem_validDeg_and_qZero p.inputs a v hm).2
    exact False.elim (hh (by rw [show qOfPoly v = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero))
  obtain ⟨cover, touches, _, hcover, hunit, hcost⟩ := scan S p.ops p.outputs [] cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hk hs
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  have hsub : ws.Sublist (collectEssMulWedges m p.ops p.outputs) :=
    ExactProducts.sublist p.ops m p.outputs
  have hspan := ExactProducts.spans_outputs p hr hc
  let all := (List.finRange 32).map unitVec
  let missed := all.filter (fun e => decide (e ∉ touches))
  let hit := all.filter (fun e => !(decide (e ∉ touches)))
  have hall : all.Nodup := units_nodup (List.nodup_finRange _)
  have hsplit : 32 = missed.length + hit.length := by
    have he := filter_partition_length (fun e => decide (e ∉ touches))
      (fun e => !(decide (e ∉ touches))) all (fun _ _ => rfl)
    simpa [all, missed, hit] using he
  have hhit : hit.length ≤ touches.length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ hall)
    intro e he
    have hb := (mem_filter_imp _ he).2
    change (!(decide (e ∉ touches))) = true at hb
    simpa using hb
  have hfreq : ∀ e ∈ missed, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length := by
    intro e he
    obtain ⟨ha, hb⟩ := mem_filter_imp _ he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    have hn : unitVec u ∉ touches := of_decide_eq_true hb
    apply Nat.le_trans (wedges_filter_hasU_ge_4 u ws hspan)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun w hw hw' =>
      decide_eq_true (hunit u hn (init_unit p.inputs hlen u) w (hsub.subset hw) hw'))
  have hinc := FreshForms.frequent_operand_cover ws cover missed hspan
    (fun w hw => hcover w (hsub.subset hw)) (List.Pairwise.filter _ hall) hfreq
  have hl := hsub.length_le
  have hcheap : cheap.length = S := by simp [cheap]
  rw [hcheap] at hcost
  unfold opsReadsAbove
  dsimp only [ws, m] at hcost hinc hl ⊢
  omega

end Matmul4x4.Proofs.OperandMixing
