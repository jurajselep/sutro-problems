import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Cap448FamilyCounts
import Matmul4x4.Proofs.MixedSupply
import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.QuadraticReserve
import Matmul4x4.Proofs.ResidentCut

section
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
end

section
namespace Matmul4x4.Proofs.FirstSpill

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical
set_option maxHeartbeats 2000000

private theorem qadd_zero (q : QuadForm) : qAdd q qZero = q := by
  funext i j
  exact bxor_false (q i j)

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem mixed_zero (qs : List QuadForm) (gs : List LinVec) : Mixed qs gs qZero := by
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  rw [qadd_zero]
  intro i
  exact inSpan_zero linXorMod _

private theorem mixed_add {qs : List QuadForm} {gs : List LinVec} {u v : QuadForm}
    (hu : Mixed qs gs u) (hv : Mixed qs gs v) : Mixed qs gs (qAdd u v) := by
  obtain ⟨r, hr, hur⟩ := hu
  obtain ⟨s, hs, hvs⟩ := hv
  refine ⟨qAdd r s, inSpan_add quadXorMod _ hr hs, ?_⟩
  have he : qAdd (qAdd u v) (qAdd r s) = qAdd (qAdd u r) (qAdd v s) := by
    funext i j
    simp only [qAdd]
    cases u i j <;> cases v i j <;> cases r i j <;> cases s i j <;> rfl
  rw [he]
  exact imInSpan_qAdd hur hvs

private theorem q_of_read {S : Nat} {m : Mem} {ss : List Nat} {a : Nat} {v : Poly}
    (ha : a ∈ ss) (hv : memGet m a = some v)
    (h : readPredCount isQNonZero S m ss = 0) : a ≤ S ∨ qOfPoly v = qZero := by
  induction ss with
  | nil => simp at ha
  | cons s ss ih =>
    simp only [readPredCount, sumList_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · by_cases ha : S < a
      · right
        apply Classical.byContradiction
        intro hn
        simp [hv, ha, show isQNonZero v from hn, b2n] at h
      · exact Or.inl (by omega)
    · exact ih ha (by unfold readPredCount; omega)

private theorem mixed_extend {qs : List QuadForm} {gs extra : List LinVec} {q : QuadForm}
    (h : Mixed qs gs q) : Mixed qs (gs ++ extra) q := by
  obtain ⟨r, hr, him⟩ := h
  exact ⟨r, hr, imInSpan_mono (fun g hg => List.mem_append_left _ hg) him⟩

/-- Collect the linear forms read from outside the scratchpad. Within it,
    every quadratic form stays in the span of the initial quadratic seeds
    and wedges of the collected linear forms. -/
private theorem run_mixed (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero S m ops = 0)
    (qs : List QuadForm) (gs : List LinVec)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v)) :
    ∃ gs', gs'.length ≤ gs.length + sumList (fun i => countGt S (instSrcs i)) ops ∧
      ∀ a v, 1 ≤ a → a ≤ S → memGet f a = some v → Mixed qs gs' (qOfPoly v) := by
  induction ops generalizing m c gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨gs, by simp [sumList], fun a v ha hS hv => (hm a v ha hS hv).2⟩
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some next =>
      obtain ⟨m', c'⟩ := next
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hz
      have hhead : readPredCount isQNonZero S m (instSrcs i) = 0 := by omega
      let extra := ((instSrcs i).filter (fun a => decide (a > S))).map
        (fun a => lOfPoly ((memGet m a).getD []))
      have he : extra.length = countGt S (instSrcs i) := by
        simp only [extra, List.length_map]
        exact filter_gt_len_eq_countGt S _
      let gg := gs ++ extra
      have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
          InSpan linXorMod gg (lOfPoly v) ∧ Mixed qs gg (qOfPoly v) := by
        intro a v ha hv
        by_cases hb : a ≤ S
        · obtain ⟨hl,hq⟩ := hm a v ((stepInst_srcs_pos hs).2 a ha).1 hb hv
          exact ⟨inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod gg (List.mem_append_left _ hg)) hl,
            mixed_extend hq⟩
        · have hq := (q_of_read ha hv hhead).resolve_left hb
          refine ⟨inSpan_mem linXorMod gg (List.mem_append_right _ ?_), hq ▸ mixed_zero qs gg⟩
          exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (by omega)⟩, by simp [hv]⟩
      have hdst : ∀ v, memGet m' (instDst i) = some v →
          InSpan linXorMod gg (lOfPoly v) ∧ Mixed qs gg (qOfPoly v) := by
        cases i with
        | copy d s =>
          obtain ⟨w,hw,rfl⟩ := stepInst_copy_inv hs
          intro v hv
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact hsrc s w (by simp [instSrcs]) hw
        | add d s t | sub d s t =>
          obtain ⟨u,w,hu,hw,rfl⟩ := by
            first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
          intro v hv
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          have h1 := hsrc s u (by simp [instSrcs]) hu
          have h2 := hsrc t w (by simp [instSrcs]) hw
          first
          | rw [lOfPoly_polyAdd, qOfPoly_polyAdd]
          | rw [lOfPoly_polySub, qOfPoly_polySub]
          exact ⟨inSpan_add linXorMod gg h1.1 h2.1, mixed_add h1.2 h2.2⟩
        | mul d s t =>
          obtain ⟨u,w,z,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
          intro v hv
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          obtain ⟨_,hl,hq,_⟩ := polyMulChecked_props (hd s u hu) (hd t w hw) hprod
          refine ⟨hl ▸ inSpan_zero linXorMod gg, qZero, inSpan_zero quadXorMod qs, ?_⟩
          intro j
          rw [qadd_zero, hq, iota_wedge]
          exact inSpan_add linXorMod gg
            (inSpan_vScale gg _ (hsrc t w (by simp [instSrcs]) hw).1)
            (inSpan_vScale gg _ (hsrc s u (by simp [instSrcs]) hu).1)
      have hnext : ∀ a v, 1 ≤ a → a ≤ S → memGet m' a = some v →
          InSpan linXorMod gg (lOfPoly v) ∧ Mixed qs gg (qOfPoly v) := by
        intro a v ha hb hv
        by_cases h : a = instDst i
        · subst a
          exact hdst v hv
        · obtain ⟨hl,hq⟩ := hm a v ha hb (by rwa [stepInst_other_eq hs h] at hv)
          exact ⟨inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod gg (List.mem_append_left _ hg)) hl,
            mixed_extend hq⟩
      obtain ⟨out,hlen,hout⟩ := ih hr (stepInst_preserves_validDeg hd hs) (by omega) gg hnext
      refine ⟨out, ?_, hout⟩
      simp only [gg, List.length_append, he] at hlen
      rw [sumList_cons]
      omega

private theorem expected_quad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have hi : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [hi]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

private theorem finish (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf)) (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero S m ops = 0)
    (p : Program) (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove S p = 0)
    (qs : List QuadForm) (gs : List LinVec) (hq : qs.length ≤ 1)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v)) :
    32 ≤ gs.length + sumList (fun i => countGt S (instSrcs i)) ops := by
  -- Even with one independent quadratic seed, the sixteen outputs require
  -- a span of at least thirty-two linear directions.
  obtain ⟨gs', hlen, hfinal⟩ := run_mixed S ops hr hd hz qs gs hm
  obtain ⟨houtlen, hpos, hf⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at houtlen
  have hspan : ∀ i ∈ finList 16, Mixed qs gs' (cOutIdx i) := by
    intro i _
    have hi : i.val < p.outputs.length := by omega
    have ha := nthDef_mem 0 p.outputs i.val hi
    have hle : nthDef 0 p.outputs i.val ≤ S := by
      have hfilter := filter_gt_len_eq_countGt S p.outputs
      have hempty : (p.outputs.filter (fun a => decide (a > S))).length = 0 := by
        unfold exitReadsAbove at he
        omega
      apply Classical.byContradiction
      intro hn
      have hh := List.mem_filter.mpr ⟨ha, decide_eq_true (show nthDef 0 p.outputs i.val > S by omega)⟩
      exact List.ne_nil_of_mem hh (List.length_eq_zero_iff.mp hempty)
    rw [← expected_quad]
    exact hfinal _ _ (hpos _ ha) hle (hf _ hi)
  have hdim := loomis_whitney_minDim (finList 16) qs gs' (noDup_finList 16) hspan
  rw [length_finList] at hdim
  have hcq : qs.length = 0 ∨ qs.length = 1 := by omega
  rcases hcq with h | h <;> rw [h] at hdim <;>
    (change 32 ≤ gs'.length at hdim; omega)

/-- Stop at the first outside read or the first nonzero quadratic write
    into the scratchpad. An outside read reduces the remaining budget. A
    quadratic write consumes a slot and contributes one quadratic seed. -/
private theorem scan (S : Nat) (hs32 : S < 32) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero S m ops = 0)
    (hpure : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → qOfPoly v = qZero)
    (p : Program) (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove S p = 0) :
    33 ≤ S + sumList (fun i => countGt S (instSrcs i)) ops := by
  let slots := (List.range S).map (· + 1)
  have hslots : ∀ a, 1 ≤ a → a ≤ S → a ∈ slots := by
    intro a ha hb
    exact List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  have hslotsLen : slots.length = S := by simp [slots]
  induction ops generalizing m c with
  | nil =>
    have hh := finish S [] hr hd hz p hc he [] (slots.map fun a => lOfPoly ((memGet m a).getD []))
      (by simp) (by
        intro a v ha hb hv
        refine ⟨inSpan_mem linXorMod _ (List.mem_map.mpr ⟨a,hslots a ha hb,by simp [hv]⟩), ?_⟩
        rw [hpure a v ha hb hv]
        exact mixed_zero _ _)
    simp only [List.length_map, hslotsLen, sumList] at hh
    omega
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some next =>
      obtain ⟨m', c'⟩ := next
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hz
      have hhead : readPredCount isQNonZero S m (instSrcs i) = 0 := by omega
      have htail : traceCount isQNonZero S m' tail = 0 := by omega
      have hd' := stepInst_preserves_validDeg hd hs
      have hnew : ∀ v, memGet m' (instDst i) = some v → qOfPoly v ≠ qZero → lOfPoly v = vZero := by
        have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v → qOfPoly v = qZero := by
          intro a v ha hv
          rcases q_of_read ha hv hhead with hb | hq
          · exact hpure a v ((stepInst_srcs_pos hs).2 a ha).1 hb hv
          · exact hq
        cases i with
        | copy d s =>
          obtain ⟨w,hw,rfl⟩ := stepInst_copy_inv hs
          intro v hv hn
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact False.elim (hn (hsrc s w (by simp [instSrcs]) hw))
        | add d s t | sub d s t =>
          obtain ⟨u,w,hu,hw,rfl⟩ := by
            first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
          intro v hv hn
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact False.elim (hn (by
            first | rw [qOfPoly_polyAdd] | rw [qOfPoly_polySub]
            rw [hsrc s u (by simp [instSrcs]) hu, hsrc t w (by simp [instSrcs]) hw, qadd_zero]))
        | mul d s t =>
          obtain ⟨u,w,z,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
          intro v hv _
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact (polyMulChecked_props (hd s u hu) (hd t w hw) hprod).2.1
      rw [sumList_cons]
      by_cases hl : ∃ v, 1 ≤ instDst i ∧ instDst i ≤ S ∧ memGet m' (instDst i) = some v ∧ qOfPoly v ≠ qZero
      · obtain ⟨v,hlo,hhi,hv,hq⟩ := hl
        let gs := (slots.erase (instDst i)).map fun a => lOfPoly ((memGet m' a).getD [])
        have hlen : gs.length = S-1 := by
          simp only [gs, List.length_map, List.length_erase_of_mem (hslots _ hlo hhi), hslotsLen]
        have hh := finish S tail hr hd' htail p hc he [qOfPoly v] gs (by simp) (by
          intro a w ha hb hw
          by_cases hx : a = instDst i
          · subst a
            have heq : w = v := Option.some.inj (hw.symm.trans hv)
            subst w
            refine ⟨hnew v hv hq ▸ inSpan_zero linXorMod gs, qOfPoly v, ?_, ?_⟩
            · exact inSpan_mem quadXorMod _ (by simp)
            · have hz' : qAdd (qOfPoly v) (qOfPoly v) = qZero := by
                funext j k; exact bxor_self _
              rw [hz']
              intro j
              exact inSpan_zero linXorMod gs
          · refine ⟨inSpan_mem linXorMod gs (List.mem_map.mpr ⟨a, (List.mem_erase_of_ne hx).mpr (hslots a ha hb), by simp [hw]⟩), ?_⟩
            rw [hpure a w ha hb (by rwa [stepInst_other_eq hs hx] at hw)]
            exact mixed_zero _ _)
        omega
      · have hp' : ∀ a v, 1 ≤ a → a ≤ S → memGet m' a = some v → qOfPoly v = qZero := by
          intro a v ha hb hv
          by_cases h : a = instDst i
          · subst a
            exact Classical.byContradiction (fun hn => hl ⟨v,ha,hb,hv,hn⟩)
          · exact hpure a v ha hb (by rwa [stepInst_other_eq hs h] at hv)
        by_cases hpaid : countGt S (instSrcs i) = 0
        · have hh := ih hr hd' htail hp'
          omega
        · have hh := finish S tail hr hd' htail p hc he [] (slots.map fun a => lOfPoly ((memGet m' a).getD []))
            (by simp) (by
              intro a v ha hb hv
              refine ⟨inSpan_mem linXorMod _ (List.mem_map.mpr ⟨a,hslots a ha hb,by simp [hv]⟩), ?_⟩
              rw [hp' a v ha hb hv]
              exact mixed_zero _ _)
          simp only [List.length_map, hslotsLen] at hh
          omega

/-- Above any scratchpad smaller than the input, a spill or an extra read
    is necessary before the execution can make room for its first product. -/
theorem tier25_ge_eight (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    8 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p := by
  have hqz := traceQZeroAbove_ge_sub 25 p hr hc
  have hsplit := opsReadsAbove_eq_two_split 25 p.ops hr
  unfold opsReadsAbove
  apply Classical.byContradiction
  intro hn
  have hz : traceCount isQNonZero 25 (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  have he : exitReadsAbove 25 p = 0 := by omega
  have hs := scan 25 (by decide) p.ops hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) hz
    (fun a v _ _ h => (initMem_validDeg_and_qZero p.inputs a v h).2) p hc he
  omega

end Matmul4x4.Proofs.FirstSpill
end

section
namespace Matmul4x4.Proofs.Cap448FamilyProgram

open Classical
open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

def Removed (p c d : Nat) : Prop :=
  (p = 36 ∧ c = 0 ∧ d = 51) ∨ (p = 36 ∧ c = 1 ∧ d = 52) ∨
  (p = 40 ∧ c = 2 ∧ d = 44)

instance (p c d : Nat) : Decidable (Removed p c d) := by
  unfold Removed
  infer_instance

private theorem arrival_refutes (c n₀ n₁ n₄ m q t p q₁ e r d H D clean mix : Nat)
    (touch1 : 31 ≤ c+n₁) (touch4 : 28 ≤ c+n₄)
    (exit4 : 12 ≤ e) (spill : 13 ≤ q+e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cap : n₁+n₄+m+q+t+p+q₁+e+r ≤ 387)
    (incidence : c+(c+3)/4+120 ≤ H)
    (hall9 : 2*H+76 ≤ 3*c+2*n₀+4*p+2*r+2*d)
    (cover4 : D ≤ n₁+m+d+4) (cover9 : D+22 ≤ c+n₁+r+d)
    (combined9 : 2*D ≤ c+n₀+r+2*d+10)
    (overlap : q ≤ 2 → 96 ≤ 3*n₄+m+q+2*(q-1))
    (finals : q ≤ 2 → TwoFinalCuts.loss q ≤ n₄+m)
    (visibility : (p ≤ 38 ∨ 4*p < 152+3*clean+(clean+3)/4) →
      485+5*clean ≤ 4*D+8*p)
    (raw : 32+2*D+mix ≤ clean+2*(4+m+n₀+d))
    (mask : 32+2*D+mix ≤ clean+2*(4+m+n₀+(2^mix-1))) :
    ¬ Removed p c D := by
  intro gone
  rcases gone with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have vis := visibility (Or.inl (by decide))
    have mixBound : mix ≤ 1 := by omega
    have cases : mix = 0 ∨ mix = 1 := by omega
    rcases cases with rfl | rfl <;> simp at mask <;> omega
  · have vis := visibility (Or.inl (by decide))
    have mixBound : mix ≤ 2 := by omega
    have cases : mix = 0 ∨ mix = 1 ∨ mix = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp at mask <;> omega
  · have cl : clean ≤ 2 := by
      apply Classical.byContradiction
      intro high
      have vis := visibility (Or.inr (by omega))
      omega
    have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
    rcases cases with rfl | rfl | rfl | many
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · omega

/-- The surviving product and direction counts leave insufficient read supply
for a disjoint component ledger. The inequality uses the same exact products,
cancellation reads and pure arrivals as the program census. -/
def ResidualSupply (p : Program) (prod directions : Nat) : Prop :=
  let mem := List.zip p.inputs (symbolicInputs 4)
  let supply := 4 + traceMulQZero 4 mem p.ops + traceNonMulQZero 0 mem p.ops
  ((prod = 37 ∧ directions = 48) ∨ (prod = 38 ∧ directions = 46)) →
    (opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20) ∧
    (∀ clean : Nat, 485 + 5*clean ≤ 4*directions + 8*prod →
      6*(32+directions) > 6*(supply+cancellationReads mem p.ops)+2*clean+2*prod)

private theorem residual_arithmetic (n₀ n₁ n₄ m q t p q₁ e r d D : Nat)
    (touch4 : 28 ≤ n₄) (spill : 13 ≤ q+e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cap : n₁+n₄+m+q+t+p+q₁+e+r ≤ 387)
    (cover9 : D+22 ≤ n₁+r+d)
    (small : (p = 37 ∧ D = 48) ∨ (p = 38 ∧ D = 46))
    (clean : Nat) (vis : 485+5*clean ≤ 4*D+8*p) :
    6*(32+D) > 6*(4+m+n₀+d)+2*clean+2*p := by
  rcases small with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem residual_tier16 (n₀ n₁ n₄ m q t p q₁ e r d D clean mix : Nat)
    (touch1 : 31 ≤ n₁) (touch4 : 28 ≤ n₄) (exit4 : 12 ≤ e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cover9 : D+22 ≤ n₁+r+d) (combined9 : 2*D ≤ n₀+r+2*d+10)
    (finals : q ≤ 2 → TwoFinalCuts.loss q ≤ n₄+m)
    (small : (p = 37 ∧ D = 48) ∨ (p = 38 ∧ D = 46))
    (vis : 485+5*clean ≤ 4*D+8*p)
    (raw : 32+2*D+mix ≤ clean+2*(4+m+n₀+d)) :
    387 ≤ n₁+n₄+m+q+t+p+q₁+e+r := by
  rcases small with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases (show q=0 ∨ q=1 ∨ q=2 ∨ 3≤q by omega) with h | h | h | h
     · subst q; have bound := finals (by decide); simp [TwoFinalCuts.loss] at bound; omega
     · subst q; have bound := finals (by decide); simp [TwoFinalCuts.loss] at bound; omega
     · subst q; have bound := finals (by decide); simp [TwoFinalCuts.loss] at bound; omega
     · omega)

/-- Every program at cost at most 448 has one of eighteen physical endpoint profiles.
The product list and its distinct endpoint count belong to the given program. -/
theorem program_families_with_supply (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost ≤ 448) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      ¬ Removed ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      (freq.length = 0 → ResidualSupply p ws.length
        (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd)) := by
  dsimp only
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
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hspill25 : 10 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p :=
    RankLossResult.rank_loss_reads p hv 25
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
    UntouchedRank.missed_directions_exact p hlen_in hpos_in hnd_in hrun hcol
  let prod := (collectEssMulWedgesExact initMem p.ops p.outputs).length
  have hsub := (ExactProducts.sublist p.ops initMem p.outputs).length_le
  have hreserve := joint_quadratic_reads_reserved p hrun hcol
  have hspill := ResidentCut.exit_or_spill p hrun hcol
  have hoverlap := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  -- The nine-cell tier has at least 23 − c nonmultiplication reads and
  -- seven exit reads, leaving only its remaining budget for product operands.
  have hspill9 := ResidentCut.exit_or_spill_at 9 (by decide) p hrun hcol
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hqz_sp9 := traceQZero_eq_nonMul_add_mul 9 p.ops initMem
  have hbudget9 : 31 + traceMulQZero 9 initMem p.ops ≤
      frequent.length + (opsReadsAbove 9 p + exitReadsAbove 9 p) := by
    have htouch9 := htouched 9
    unfold opsReadsAbove
    dsimp only [initMem] at *
    omega
  let r₉ := opsReadsAbove 9 p + exitReadsAbove 9 p
  let cancels := cancellationReads initMem p.ops
  have hreserve0 := QuadraticReserve.reserve p hrun hcol
  have hsplit0two := opsReadsAbove_eq_two_split 0 p.ops hrun
  have hqreserve : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 + cancels ≤
      opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem, cancels] at *
    omega
  have htwo (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      TwoFinalCuts.loss (traceCount isQNonZero 4 initMem p.ops) ≤
        traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops := by
    have h := TwoFinalCuts.small_quadratic_budget p hlen_in hnd_in hrun hcol hq
    exact hqz_sp4 ▸ h

  have hcap : opsReadsAbove 0 p +
      (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
      (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
       traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 387 := by
    dsimp only [prod, initMem, r₉] at *
    unfold opsReadsAbove at hcw9 hcw16 hspill25 htier ⊢
    omega
  let H := SmallProductTierCovers.incidence frequent.length prod
  let G := (frequent.length + 3) / 4
  have hI : frequent.length + G + 120 ≤ H := by
    dsimp only [H, G, SmallProductTierCovers.incidence, StrictTierCovers.incidence]
    omega
  have hP : 40 ≤ prod ∨ 121 ≤ H := by
    by_cases hx : prod < 40
    · apply Or.inr
      change 121 ≤ SmallProductTierCovers.incidence frequent.length prod
      unfold SmallProductTierCovers.incidence StrictTierCovers.incidence
      rw [ite_eq_left hx]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · exact Or.inl (by omega)
  obtain ⟨hcombined4, hpaired4, hhall4⟩ :=
    SmallProductTierCovers.at_tier 4 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9, hpairS9, hhallS9⟩ :=
    SmallProductTierCovers.at_tier 9 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  have hcreate4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).2.2
  have hcreate9 := (SmallProductTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).2.2
  let ws := collectEssMulWedgesExact initMem p.ops p.outputs
  let vertices := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
  have vmin (ys : List LinVec) (cov : ∀ w ∈ ws, w.1∈ys ∧ w.2∈ys) : vertices ≤ ys.length :=
    SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd ys cov
  obtain ⟨ks,hks,hcov⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hphys := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger ws ks frequent
    (ExactProducts.spans_outputs p hrun hcol) hcov hnd hfreq
  obtain ⟨k4,cover4,bound4⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  obtain ⟨k9,cover9,bound9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  obtain ⟨full,cheap,hfull,hcheap,both⟩ := CheapScan.combined_cover 9 p hrun
  have dv4 := vmin k4 cover4
  have dv9 := vmin k9 cover9
  have dvf := vmin full hfull
  have dvc := vmin cheap hcheap
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  obtain ⟨full4,cheap4,hfull4,hcheap4,both4⟩ := CheapScan.combined_cover 4 p hrun
  have df4 := vmin full4 hfull4
  have dc4 := vmin cheap4 hcheap4
  have hcopyR9 := (SmallProductTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).1
  have hcopyR4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).1
  refine ⟨frequent,hnd,hfreq,?_,?_,?_⟩
  · apply Cap448FamilyCounts.classify frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
      prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G vertices
    · exact htouched 1
    · exact htouched 4
    · exact hcut3
    · exact hexit4
    · dsimp only [initMem] at *; omega
    · exact hcw9
    · omega
    · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
    · dsimp only [prod,cancels,initMem,H,G] at hhall4 hI ⊢; omega
    · dsimp only [prod,cancels,initMem,H,G,r₉] at hhallS9 hI hbudget9 ⊢; omega
    · omega
    · dsimp only [G]; omega
    · dsimp only [G]; omega
    · exact hI
    · dsimp only [prod, cancels, initMem, H] at hpaired4 ⊢; omega
    · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
    · dsimp only [prod, cancels, initMem, H] at hcombined4 ⊢; omega
    · dsimp only [prod, cancels, initMem, H, r₉] at hcombined9 hbudget9 ⊢; omega
    · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
    · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
    · dsimp only [prod, initMem, H] at hcopyR4 hrecs_32 ⊢; omega
    · dsimp only [prod, initMem, H,r₉] at hcopyR9 hrecs_32 hbudget9 ⊢; omega
    · dsimp only [vertices,H,ws,prod] at hphys hks ⊢; omega
    · dsimp only [initMem,cancels] at bound4 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
    · dsimp only [initMem,cancels] at both4 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
    · exact hoverlap
    · exact htwo
    · exact hP
    · dsimp only [prod, initMem, H] at hcreate4 hrecs_32 ⊢
      rcases hcreate4 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · dsimp only [prod, initMem, H, r₉] at hcreate9 hrecs_32 hbudget9 ⊢
      rcases hcreate9 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  
    · by_cases vis : prod ≤ 38 ∨ 4*prod < 152+3*frequent.length+(frequent.length+3)/4
      · apply Or.inr
        have hl : 122+frequent.length+frequent.length/4 ≤ H := by
          unfold H SmallProductTierCovers.incidence
          rw [ite_eq_left vis]
          exact Nat.le_max_right _ _
        omega
      · exact Or.inl ⟨by dsimp only [G]; omega, by omega⟩
  · obtain ⟨clean, _, vis, mask, raw⟩ := MixedSupply.program_budget 4 p hv
    apply arrival_refutes frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
      (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
      (exitReadsAbove 4 p) r₉ cancels H vertices clean (MixedSupply.mixed initMem p.ops)
    · exact htouched 1
    · exact htouched 4
    · exact hexit4
    · dsimp only [initMem] at *; omega
    · omega
    · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
    · omega
    · exact hI
    · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
    · dsimp only [initMem,cancels] at bound4 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
    · exact hoverlap
    · exact htwo
    · exact vis
    · exact raw
    · exact mask

  · intro zero
    dsimp only [ResidualSupply]
    intro family
    change (prod = 37 ∧ vertices = 48) ∨ (prod = 38 ∧ vertices = 46) at family
    have touch1 : 31 ≤ traceNonMulQZero 1 initMem p.ops := by
      have h := htouched 1
      change 31 ≤ frequent.length + traceNonMulQZero 1 initMem p.ops at h
      omega
    have touch4 : 28 ≤ traceNonMulQZero 4 initMem p.ops := by
      have h := htouched 4
      change 28 ≤ frequent.length + traceNonMulQZero 4 initMem p.ops at h
      omega
    constructor
    · obtain ⟨clean, _, vis, _, raw⟩ := MixedSupply.program_budget 4 p hv
      have small : prod ≤ 38 := by rcases family with ⟨hp,_⟩ | ⟨hp,_⟩ <;> omega
      have strong := vis (Or.inl small)
      have lo := residual_tier16 (traceNonMulQZero 0 initMem p.ops)
        (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
        (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
        (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
        (exitReadsAbove 4 p) r₉ cancels vertices clean (MixedSupply.mixed initMem p.ops)
        touch1 touch4 hexit4 (by omega)
        (by dsimp only [prod,cancels,initMem] at hreserve ⊢; omega)
        (by dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega)
        (by dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega)
        htwo family strong raw
      dsimp only [prod, initMem, r₉] at *
      unfold opsReadsAbove at lo hspill25 htier ⊢
      omega
    · intro clean vis
      apply residual_arithmetic (traceNonMulQZero 0 initMem p.ops)
        (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
        (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
        (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
        (exitReadsAbove 4 p) r₉ cancels vertices _ _ _ _ _ _ family clean vis
      · exact touch4
      · dsimp only [initMem] at *
        omega
      · omega
      · dsimp only [prod, cancels, initMem] at hreserve ⊢
        omega
      · omega
      · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢
        omega


end Matmul4x4.Proofs.Cap448FamilyProgram
end
