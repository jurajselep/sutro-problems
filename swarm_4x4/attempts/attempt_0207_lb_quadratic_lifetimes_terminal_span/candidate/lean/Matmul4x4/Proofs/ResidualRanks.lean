import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.ResidualRanks

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole

/-- The dimension of the common contraction space of a family of residual forms. -/
def JointImDimLe (forms : List QuadForm) (rankBound : Nat) : Prop :=
  ∃ rows : List LinVec, rows.length ≤ rankBound ∧
    ∀ form ∈ forms, ∀ i, InSpan linXorMod rows (iota form i)

private theorem comb_rows (rows : List LinVec) (i : Fin 32) (forms : List QuadForm)
    (h : ∀ form ∈ forms, InSpan linXorMod rows (iota form i)) (mask : Nat) :
    InSpan linXorMod rows (iota (comb quadXorMod forms mask) i) := by
  induction forms generalizing mask with
  | nil =>
    exact inSpan_zero linXorMod rows
  | cons form rest ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (mask / 2)
    simp only [comb]
    split
    · exact inSpan_add linXorMod rows (h form (List.mem_cons_self ..)) ht
    · exact ht

private theorem source_rows (sources : List (QuadForm × Nat))
    (h : ∀ s ∈ sources, ImDimLe s.1 s.2) :
    JointImDimLe (sources.map Prod.fst) (sources.map Prod.snd).sum := by
  induction sources with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons source rest ih =>
    obtain ⟨head, hhead, hsh⟩ := h source (by simp)
    obtain ⟨tail, htail, hst⟩ := ih (fun s hs => h s (by simp [hs]))
    refine ⟨head ++ tail, ?_, ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega
    · intro form hf i
      simp only [List.map_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact inSpan_mono linXorMod head
          (fun _ hr => inSpan_mem _ _ (List.mem_append_left _ hr)) (hsh i)
      · exact inSpan_mono linXorMod tail
          (fun _ hr => inSpan_mem _ _ (List.mem_append_right _ hr)) (hst form hf i)

private theorem map_comb (project : QuadForm → QuadForm)
    (hz : project qZero = qZero)
    (ha : ∀ a b, project (qAdd a b) = qAdd (project a) (project b))
    (sources : List QuadForm) (mask : Nat) :
    project (comb quadXorMod sources mask) =
      comb quadXorMod (sources.map project) mask := by
  induction sources generalizing mask with
  | nil => exact hz
  | cons s tail ih =>
    simp only [List.map_cons, comb]
    split
    · change project (qAdd s (comb quadXorMod tail (mask / 2))) = _
      rw [ha, ih]
      rfl
    · exact ih _

private theorem map_span_paid (project : QuadForm → QuadForm)
    (hz : project qZero = qZero)
    (ha : ∀ a b, project (qAdd a b) = qAdd (project a) (project b))
    {free paid : List QuadForm} (hfree : ∀ q ∈ free, project q = qZero)
    {q : QuadForm} (h : InSpan quadXorMod (free ++ paid) q) :
    InSpan quadXorMod (paid.map project) (project q) := by
  obtain ⟨mask, hmask, rfl⟩ := h
  clear hmask
  rw [map_comb project hz ha]
  induction free generalizing mask with
  | nil =>
    exact inSpan_mono quadXorMod (paid.map project)
      (fun _ h => inSpan_mem _ _ h)
      (by
        clear hfree
        induction paid generalizing mask with
        | nil => exact inSpan_zero _ _
        | cons g rest ih =>
          simp only [List.nil_append, List.map_cons, comb]
          have hs : InSpan quadXorMod (project g :: rest.map project)
              (comb quadXorMod (rest.map project) (mask / 2)) :=
            inSpan_mono quadXorMod (rest.map project)
              (fun _ h => inSpan_mem _ _ (List.mem_cons_of_mem _ h)) (ih (mask / 2))
          split
          · exact inSpan_add _ _ (inSpan_mem _ _ (by simp)) hs
          · exact hs)
  | cons g rest ih =>
    simp only [List.cons_append, List.map_cons, comb]
    have ht := ih (fun s hs => hfree s (List.mem_cons_of_mem _ hs)) (mask / 2)
    split
    · change InSpan quadXorMod _ (qAdd (project g) _)
      rw [hfree g (List.mem_cons_self ..), show ∀ q, qAdd qZero q = q from quadXorMod.zero_add]
      exact ht
    · exact ht

/-- Once free generators are killed, the row-space rank of any group of
residual targets is bounded by the sum of the projected ranks of paid sources.
The same source is charged once for the entire group. -/
theorem tier_rank_capacity (project : QuadForm → QuadForm)
    (hz : project qZero = qZero)
    (ha : ∀ a b, project (qAdd a b) = qAdd (project a) (project b))
    (free : List QuadForm) (paid : List (QuadForm × Nat)) (group : List QuadForm)
    (hfree : ∀ q ∈ free, project q = qZero)
    (hpaid : ∀ s ∈ paid, ImDimLe (project s.1) s.2)
    (hspan : ∀ q ∈ group, InSpan quadXorMod (free ++ paid.map Prod.fst) q) :
    JointImDimLe (group.map project) (paid.map Prod.snd).sum := by
  let projected := paid.map (fun s => (project s.1, s.2))
  have h := source_rows projected (by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hpaid t ht)
  simp only [projected, List.map_map, Function.comp_def] at h
  obtain ⟨rows, hlen, hrows⟩ := h
  refine ⟨rows, hlen, ?_⟩
  intro form hf i
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
  obtain ⟨mask, _, he⟩ := map_span_paid project hz ha hfree (hspan q hq)
  rw [← he]
  simp only [List.map_map, Function.comp_def]
  exact comb_rows rows i _ (fun g hg => hrows g hg i) mask

/-- A source identity is required whenever some residual target escapes the
span of all other available identities, including free sources. -/
theorem mandatory_source {ι : Type} (form : ι → QuadForm)
    (free : List QuadForm) (available used : List ι) (source : ι) (target : QuadForm)
    [DecidableEq ι] (hused : used ⊆ available)
    (hspan : InSpan quadXorMod (free ++ used.map form) target)
    (hwitness : ¬ InSpan quadXorMod
      (free ++ (available.filter fun x => decide (x ≠ source)).map form) target)
    : source ∈ used := by
  by_cases hn : source ∈ used
  · exact hn
  exfalso
  apply hwitness
  apply inSpan_mono quadXorMod _ _ hspan
  intro q hq
  rcases List.mem_append.mp hq with hf | hu
  · exact inSpan_mem _ _ (List.mem_append_left _ hf)
  · obtain ⟨u, hmem, huf⟩ := List.mem_map.mp hu
    subst q
    refine inSpan_mem _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨hused hmem, by
      have hne : u ≠ source := fun he => hn (he ▸ hmem)
      simp [hne]⟩


open Matmul4x4.Spec Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney

/-- One entry for each quadratic-nonzero read, retaining the physical address
and allowing repeated reads of the same address. -/
noncomputable def stepReads (mem : Mem) (srcs : List Nat) : List (Nat × QuadForm) := by
  classical
  exact srcs.filterMap fun a => do
    let value ← memGet mem a
    if qOfPoly value = qZero then none else some (a, qOfPoly value)

noncomputable def operandReads (mem : Mem) : List Inst → List (Nat × QuadForm)
  | [] => []
  | i :: rest =>
    stepReads mem (instSrcs i) ++
      match stepInst mem 0 i with
      | none => []
      | some (next, _) => operandReads next rest

private theorem step_read_span {mem : Mem} {i : Inst} {a : Nat} {v : Poly}
    (ha : a ∈ instSrcs i) (hv : memGet mem a = some v) :
    InSpan quadXorMod ((stepReads mem (instSrcs i)).map Prod.snd) (qOfPoly v) := by
  classical
  by_cases hz : qOfPoly v = qZero
  · rw [hz]
    exact inSpan_zero quadXorMod _
  · apply inSpan_mem
    apply List.mem_map.mpr
    refine ⟨(a, qOfPoly v), List.mem_filterMap.mpr ⟨a, ha, ?_⟩, rfl⟩
    simp [hv, hz]

private theorem step_read_count (S : Nat) (mem : Mem) (srcs : List Nat) :
    ((stepReads mem srcs).filter (fun p => decide (S < p.1))).length =
      readPredCount isQNonZero S mem srcs := by
  classical
  induction srcs with
  | nil => rfl
  | cons a tail ih =>
    cases hv : memGet mem a with
    | none => simpa [stepReads, readPredCount, sumList_cons, hv] using ih
    | some v =>
      by_cases hq : qOfPoly v = qZero <;> by_cases ha : S < a <;>
        simp [stepReads, readPredCount, sumList_cons, hv, hq, ha, isQNonZero, b2n] at ih ⊢ <;>
        omega

theorem expensive_read_count (S : Nat) (mem : Mem) (suffix : List Inst) :
    ((operandReads mem suffix).filter (fun p => decide (S < p.1))).length =
      traceCount isQNonZero S mem suffix := by
  induction suffix generalizing mem with
  | nil => rfl
  | cons i tail ih =>
    simp only [operandReads, List.filter_append, List.length_append, step_read_count, traceCount]
    cases hs : stepInst mem 0 i with
    | none => simp
    | some state =>
      obtain ⟨next, cost⟩ := state
      simp [ih]

/-- A rank-above-two form whose cell is finalized in the suffix lies in the
span of suffix instruction operands. A direct product cannot finalize it. -/
theorem written_form_span (suffix : List Inst) {mem finalMem : Mem} {cost finalCost : Nat}
    (hr : runOps mem cost suffix = some (finalMem, finalCost))
    (hvalid : ∀ a v, memGet mem a = some v → ValidDeg v)
    {a : Nat} {v : Poly} (hwrite : a ∈ suffix.map instDst)
    (hv : memGet finalMem a = some v) (hlarge : ¬ ImDimLe (qOfPoly v) 2) :
    InSpan quadXorMod ((operandReads mem suffix).map Prod.snd) (qOfPoly v) := by
  induction suffix generalizing mem cost with
  | nil => simp at hwrite
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst mem cost i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, nextCost⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [operandReads, hs0, List.map_append]
      by_cases htail : a ∈ tail.map instDst
      · exact inSpan_mono quadXorMod _
          (fun _ h => inSpan_mem _ _ (List.mem_append_right _ h))
          (ih hr (stepInst_preserves_validDeg hvalid hs) htail)
      have ha : a = instDst i := (List.mem_cons.mp hwrite).resolve_right htail
      subst a
      rw [runOps_not_dst_eq tail hr htail] at hv
      have hread : ∀ b w, b ∈ instSrcs i → memGet mem b = some w →
          InSpan quadXorMod
            ((stepReads mem (instSrcs i)).map Prod.snd ++ (operandReads next tail).map Prod.snd)
            (qOfPoly w) := fun b w hb hw =>
        inSpan_mono quadXorMod _
          (fun _ h => inSpan_mem _ _ (List.mem_append_left _ h)) (step_read_span hb hw)
      cases i with
      | copy d s =>
        obtain ⟨w, hw, hm⟩ := stepInst_copy_inv hs
        simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        exact hread s _ (by simp [instSrcs]) hw
      | add d s t =>
        obtain ⟨w, u, hw, hu, hm⟩ := stepInst_add_inv hs
        simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        rw [qOfPoly_polyAdd]
        exact inSpan_add _ _ (hread s _ (by simp [instSrcs]) hw) (hread t _ (by simp [instSrcs]) hu)
      | sub d s t =>
        obtain ⟨w, u, hw, hu, hm⟩ := stepInst_sub_inv hs
        simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        rw [qOfPoly_polySub]
        exact inSpan_add _ _ (hread s _ (by simp [instSrcs]) hw) (hread t _ (by simp [instSrcs]) hu)
      | mul d s t =>
        obtain ⟨w, u, product, hw, hu, hprod, hm⟩ := stepInst_mul_inv hs
        simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        exfalso
        apply hlarge
        rw [(polyMulChecked_props (hvalid _ _ hw) (hvalid _ _ hu) hprod).2.2.1]
        exact imDimLe_wedge _ _


/-- Propagate only the quadratic component already present at the cut.
Each suffix multiplication contributes to the fresh-product component. -/
def residualStep (i : Inst) (state : Nat → QuadForm) : Nat → QuadForm :=
  fun a => if a = instDst i then
    match i with
    | .copy _ s => state s
    | .add _ s t | .sub _ s t => qAdd (state s) (state t)
    | .mul _ _ _ => qZero
  else state a

def residual (suffix : List Inst) (initial : Nat → QuadForm) : Nat → QuadForm :=
  suffix.foldl (fun state i => residualStep i state) initial

noncomputable def carryOperandReads (mem : Mem) (written : List Nat) :
    List Inst → List (Nat × QuadForm)
  | [] => []
  | i :: tail =>
    (stepReads mem (instSrcs i)).filter (fun p => !(written.contains p.1)) ++
      match stepInst mem 0 i with
      | none => []
      | some (next, _) => carryOperandReads next (instDst i :: written) tail

theorem carry_reads_sublist (suffix : List Inst) (mem : Mem) (written : List Nat) :
    (carryOperandReads mem written suffix).Sublist (operandReads mem suffix) := by
  induction suffix generalizing mem written with
  | nil => exact .slnil
  | cons i tail ih =>
    simp only [carryOperandReads, operandReads]
    apply List.Sublist.append List.filter_sublist
    cases hs : stepInst mem 0 i with
    | none => exact .slnil
    | some state =>
      obtain ⟨next, cost⟩ := state
      exact ih next (instDst i :: written)

def memQuad (mem : Mem) (a : Nat) : QuadForm :=
  qOfPoly ((memGet mem a).getD [])

private theorem carry_replay (suffix : List Inst) (written : List Nat)
    (state : Nat → QuadForm) (seed : List QuadForm) {mem finalMem : Mem} {c cf : Nat}
    (hr : runOps mem c suffix = some (finalMem, cf))
    (hdata : ∀ a, a ∉ written → state a = memQuad mem a)
    (hknown : ∀ a ∈ written, InSpan quadXorMod seed (state a))
    {a : Nat} (ha : a ∈ suffix.map instDst ∨ a ∈ written) :
    InSpan quadXorMod (seed ++ (carryOperandReads mem written suffix).map Prod.snd)
      (residual suffix state a) := by
  induction suffix generalizing mem c written state seed with
  | nil =>
    simpa [residual, carryOperandReads] using hknown a (by simpa using ha)
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst mem c i with
    | none => simp [hs] at hr
    | some result =>
      obtain ⟨next, cn⟩ := result
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      let inputs := ((stepReads mem (instSrcs i)).filter (fun p => !(written.contains p.1))).map Prod.snd
      have hsrc : ∀ s ∈ instSrcs i, InSpan quadXorMod (seed ++ inputs) (state s) := by
        intro s hsm
        by_cases hw : s ∈ written
        · exact inSpan_mono _ _ (fun _ h => inSpan_mem _ _ (List.mem_append_left _ h))
            (hknown s hw)
        · rw [hdata s hw]
          obtain ⟨v, hv⟩ := (stepInst_srcs_pos hs).2 s hsm |>.2
          simp only [memQuad, hv, Option.getD_some]
          classical
          by_cases hz : qOfPoly v = qZero
          · rw [hz]
            exact inSpan_zero _ _
          · apply inSpan_mem
            apply List.mem_append_right
            apply List.mem_map.mpr
            refine ⟨(s, qOfPoly v), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_filterMap.mpr ⟨s, hsm, by simp [hv, hz]⟩
            · simp [hw]
      have dataNext : ∀ b, b ∉ instDst i :: written →
          residualStep i state b = memQuad next b := by
        intro b hb
        have hne : b ≠ instDst i := fun he => hb (by simp [he])
        have hstay : b ∉ written := fun h => hb (List.mem_cons_of_mem _ h)
        simp [residualStep, hne, hdata b hstay, memQuad, stepInst_other_eq hs hne]
      have knownNext : ∀ b ∈ instDst i :: written,
          InSpan quadXorMod (seed ++ inputs) (residualStep i state b) := by
        intro b hb
        by_cases he : b = instDst i
        · subst b
          simp only [residualStep, ite_true]
          cases i with
          | copy d s => exact hsrc s (by simp [instSrcs])
          | add d s t | sub d s t =>
            exact inSpan_add _ _ (hsrc s (by simp [instSrcs])) (hsrc t (by simp [instSrcs]))
          | mul d s t => exact inSpan_zero quadXorMod _
        · simp only [residualStep, ite_eq_right he]
          exact inSpan_mono _ _ (fun _ h => inSpan_mem _ _ (List.mem_append_left _ h))
            (hknown b ((List.mem_cons.mp hb).resolve_left he))
      have ha' : a ∈ List.map instDst tail ∨ a ∈ instDst i :: written := by
        simpa only [List.map_cons, List.mem_cons, or_left_comm, or_assoc, or_comm] using ha
      have h := ih _ _ _ hr dataNext knownNext ha'
      simpa [residual, carryOperandReads, hs0, inputs, List.append_assoc] using h

/-- At a finalization cut, each unfinished output's residual form is
generated by quadratic carry operands actually read in the suffix. -/
theorem residual_span (suffix : List Inst) {mem finalMem : Mem} {c cf : Nat}
    (hr : runOps mem c suffix = some (finalMem, cf))
    {a : Nat} (ha : a ∈ suffix.map instDst) :
    InSpan quadXorMod ((carryOperandReads mem [] suffix).map Prod.snd)
      (residual suffix (memQuad mem) a) := by
  simpa using carry_replay suffix [] (memQuad mem) [] hr
    (fun _ _ => rfl) (by simp) (Or.inl ha)


private theorem constant_rank_sum {α : Type} (rankBound : Nat) (xs : List α) :
    (xs.map (fun _ => rankBound)).sum = rankBound * xs.length := by
  induction xs with
  | nil => simp
  | cons x tail ih => simp [ih, Nat.mul_succ, Nat.add_comm]

/-- Use either address tier for the same group of unfinished residuals.
The projection kills the complementary tier. The bound counts every paid
carry read at most once, even if several output residuals use it. -/
theorem residual_carry_tier_rank (suffix : List Inst) {mem finalMem : Mem} {c cf : Nat}
    (hr : runOps mem c suffix = some (finalMem, cf))
    (group : List Nat) (hgroup : ∀ a ∈ group, a ∈ suffix.map instDst)
    (select : Nat → Bool) (project : QuadForm → QuadForm)
    (hz : project qZero = qZero)
    (ha : ∀ a b, project (qAdd a b) = qAdd (project a) (project b))
    (rankBound : Nat)
    (hfree : ∀ p ∈ carryOperandReads mem [] suffix, select p.1 = false →
      project p.2 = qZero)
    (hpaid : ∀ p ∈ carryOperandReads mem [] suffix, select p.1 = true →
      ImDimLe (project p.2) rankBound) :
    JointImDimLe (group.map fun a => project (residual suffix (memQuad mem) a))
      (rankBound * ((carryOperandReads mem [] suffix).filter fun p => select p.1).length) := by
  let reads := carryOperandReads mem [] suffix
  let free := (reads.filter fun p => !(select p.1)).map Prod.snd
  let paid := (reads.filter fun p => select p.1).map (fun p => (p.2, rankBound))
  have hf : ∀ q ∈ free, project q = qZero := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hp
    exact hfree p hm (by simpa using ht)
  have hp : ∀ s ∈ paid, ImDimLe (project s.1) s.2 := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hp
    exact hpaid p hm ht
  have hspan : ∀ q ∈ group.map (residual suffix (memQuad mem)),
      InSpan quadXorMod (free ++ paid.map Prod.fst) q := by
    intro q hq
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp hq
    apply inSpan_mono quadXorMod _ _ (residual_span suffix hr (hgroup a ham))
    intro form hm
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hm
    apply inSpan_mem
    cases h : select p.1
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpm, by simp [h]⟩, rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr
        ⟨(p.2, rankBound), List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpm, h⟩, rfl⟩, rfl⟩
  obtain ⟨rows, hn, hrows⟩ := tier_rank_capacity project hz ha free paid _ hf hp hspan
  simp only [List.map_map, Function.comp_def] at hrows
  refine ⟨rows, ?_, hrows⟩
  simp only [paid, List.map_map, Function.comp_def, constant_rank_sum] at hn
  exact hn


open Matmul4x4.Proofs.FourUse

private def advanceDirect (direct : Nat → Bool) (i : Inst) : Nat → Bool :=
  fun a => if a = instDst i then isMulInst i else direct a

/-- Reads whose last write inside the window was a multiplication. -/
noncomputable def freshReads (mem : Mem) (direct : Nat → Bool) :
    List Inst → List (Nat × QuadForm)
  | [] => []
  | i :: tail =>
    (stepReads mem (instSrcs i)).filter (fun p => direct p.1) ++
      match stepInst mem 0 i with
      | none => []
      | some (next, _) => freshReads next (advanceDirect direct i) tail

private theorem q_interchange (p q r s : QuadForm) :
    qAdd (qAdd p q) (qAdd r s) = qAdd (qAdd p r) (qAdd q s) := by
  funext x y
  simp only [qAdd]
  cases p x y <;> cases q x y <;> cases r x y <;> cases s x y <;> rfl

private theorem fresh_replay (ops : List Inst) (direct : Nat → Bool)
    (state : Nat → QuadForm) (seed : List QuadForm) {m f : Mem} {c cf a : Nat}
    (run : runOps m c ops = some (f, cf))
    (valid : ∀ b v, memGet m b = some v → ValidDeg v)
    (direct_of : ∀ b, direct b = true → state b = qZero ∧ ImDimLe (memQuad m b) 2)
    (derived_of : ∀ b, direct b = false →
      InSpan quadXorMod seed (qAdd (memQuad m b) (state b)))
    (large : ¬ ImDimLe (memQuad f a) 2) :
    let reads := freshReads m direct ops
    (∀ p ∈ reads, ImDimLe p.2 2) ∧
    InSpan quadXorMod (seed ++ reads.map Prod.snd)
      (qAdd (memQuad f a) (residual ops state a)) := by
  induction ops generalizing m c direct state seed with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    have hd : direct a = false := by
      cases h : direct a
      · rfl
      · exact False.elim (large (direct_of _ h).2)
    simpa [freshReads, residual] using derived_of a hd
  | cons i tail ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some result =>
      obtain ⟨next, cn⟩ := result
      rw [hs] at run
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      let reads := (stepReads m (instSrcs i)).filter (fun p => direct p.1)
      let known := seed ++ reads.map Prod.snd
      have small : ∀ p ∈ reads, ImDimLe p.2 2 := by
        intro p hp
        obtain ⟨hm, hd⟩ := List.mem_filter.mp hp
        obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp hm
        cases hv : memGet m b with
        | none => simp [hv] at hb
        | some v =>
          by_cases hq : qOfPoly v = qZero
          · simp [hv, hq] at hb
          · have he : (b, qOfPoly v) = p := by simpa [hv, hq] using hb
            subst p
            simpa [memQuad, hv] using (direct_of b hd).2
      have widen {q} (h : InSpan quadXorMod seed q) : InSpan quadXorMod known q :=
        inSpan_mono quadXorMod _ (fun _ hp => inSpan_mem _ _ (List.mem_append_left _ hp)) h
      have hsrc : ∀ b ∈ instSrcs i,
          InSpan quadXorMod known (qAdd (memQuad m b) (state b)) := by
        intro b hb
        cases hd : direct b
        · exact widen (derived_of b hd)
        · rw [(direct_of b hd).1, show ∀ q, qAdd q qZero = q from quadXorMod.add_zero]
          obtain ⟨v, hv⟩ := ((stepInst_srcs_pos hs).2 b hb).2
          simp only [memQuad, hv, Option.getD_some]
          classical
          by_cases hz : qOfPoly v = qZero
          · rw [hz]; exact inSpan_zero _ _
          · apply inSpan_mem
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨(b, qOfPoly v),
              List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨b, hb, by simp [hv, hz]⟩, hd⟩, rfl⟩
      have stay {b} (hne : b ≠ instDst i) : memQuad next b = memQuad m b := by
        simp [memQuad, stepInst_other_eq hs hne]
      have hnDirect : ∀ b, advanceDirect direct i b = true →
          residualStep i state b = qZero ∧ ImDimLe (memQuad next b) 2 := by
        intro b hb
        by_cases he : b = instDst i
        · subst b
          cases i with
          | copy | add | sub => simp [advanceDirect, isMulInst] at hb
          | mul d s t =>
            obtain ⟨u, v, w, hu, hv, hw, hm⟩ := stepInst_mul_inv hs
            simp only [residualStep, ite_true, memQuad, hm, instDst, memGet_memSet_eq,
              Option.getD_some, true_and]
            rw [(polyMulChecked_props (valid _ _ hu) (valid _ _ hv) hw).2.2.1]
            exact imDimLe_wedge _ _
        · rw [advanceDirect, ite_eq_right he] at hb
          simpa [residualStep, he, stay he] using direct_of b hb
      have hnDerived : ∀ b, advanceDirect direct i b = false →
          InSpan quadXorMod known (qAdd (memQuad next b) (residualStep i state b)) := by
        intro b hb
        by_cases he : b = instDst i
        · subst b
          cases i with
          | mul => simp [advanceDirect, isMulInst] at hb
          | copy d s =>
            obtain ⟨u, hu, hm⟩ := stepInst_copy_inv hs
            simpa [memQuad, residualStep, hm, instDst, memGet_memSet_eq, hu] using hsrc s (by simp [instSrcs])
          | add d s t =>
            obtain ⟨u, v, hu, hv, hm⟩ := stepInst_add_inv hs
            simp [memQuad, residualStep, hm, instDst, memGet_memSet_eq, qOfPoly_polyAdd, q_interchange]
            apply inSpan_add quadXorMod known
            · simpa [memQuad, hu] using hsrc s (by simp [instSrcs])
            · simpa [memQuad, hv] using hsrc t (by simp [instSrcs])
          | sub d s t =>
            obtain ⟨u, v, hu, hv, hm⟩ := stepInst_sub_inv hs
            simp [memQuad, residualStep, hm, instDst, memGet_memSet_eq, qOfPoly_polySub, q_interchange]
            apply inSpan_add quadXorMod known
            · simpa [memQuad, hu] using hsrc s (by simp [instSrcs])
            · simpa [memQuad, hv] using hsrc t (by simp [instSrcs])
        · rw [advanceDirect, ite_eq_right he] at hb
          simpa [residualStep, he, stay he] using widen (derived_of b hb)
      obtain ⟨htRank, htSpan⟩ := ih _ _ _ run (stepInst_preserves_validDeg valid hs)
        hnDirect hnDerived
      simp only [freshReads, hs0, residual, List.foldl_cons, List.map_append]
      exact ⟨fun p hp => (List.mem_append.mp hp).elim (small p) (htRank p),
        by simpa only [known, reads, residual, List.append_assoc] using htSpan⟩

/-- If an output has rank above two, the part made by products inside the
window is spanned by the actual reads of their directly written versions. -/
theorem fresh_span (ops : List Inst) {m f : Mem} {c cf a : Nat}
    (run : runOps m c ops = some (f, cf))
    (valid : ∀ b v, memGet m b = some v → ValidDeg v)
    (large : ¬ ImDimLe (memQuad f a) 2) :
    let reads := freshReads m (fun _ => false) ops
    (∀ p ∈ reads, ImDimLe p.2 2) ∧
    InSpan quadXorMod (reads.map Prod.snd)
      (qAdd (memQuad f a) (residual ops (memQuad m) a)) := by
  have zero (q : QuadForm) : qAdd q q = qZero := by
    funext i j; exact bxor_self (q i j)
  simpa using fresh_replay ops (fun _ => false) (memQuad m) [] run valid
    (by simp) (by intro b _; rw [zero]; exact inSpan_zero _ _) large


private theorem rank_bound_of_span (reads : List (Nat × QuadForm)) (q : QuadForm)
    (small : ∀ p ∈ reads, ImDimLe p.2 2)
    (span : InSpan quadXorMod (reads.map Prod.snd) q) :
    ImDimLe q (2 * reads.length) := by
  have h := source_rows (reads.map fun p => (p.2, 2)) (by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact small p hp)
  simp only [List.map_map, Function.comp_def, constant_rank_sum] at h
  obtain ⟨rows, hlen, hrows⟩ := h
  obtain ⟨mask, _, he⟩ := span
  rw [← he]
  exact ⟨rows, hlen, fun i => comb_rows rows i _ (fun q hq => hrows q hq i) mask⟩

/-- A rank-`r` residual can account for at most `r` of the eight output
directions. The fresh component must supply the rest, and each freshly
written product version can supply at most two per charged operand read. -/
theorem fresh_reads_of_output_rank (ops : List Inst) {m f : Mem} {c cf a r : Nat}
    (run : runOps m c ops = some (f, cf))
    (valid : ∀ b v, memGet m b = some v → ValidDeg v)
    (final_rank : ¬ ImDimLe (memQuad f a) 7)
    (carry_rank : ImDimLe (residual ops (memQuad m) a) r) :
    8 - r ≤ 2 * (freshReads m (fun _ => false) ops).length := by
  let carry := residual ops (memQuad m) a
  obtain ⟨small, span⟩ := fresh_span ops run valid (fun h => final_rank (imDimLe_mono (by decide) h))
  have hf := rank_bound_of_span _ _ small span
  have hsum := imDimLe_add hf carry_rank
  have he : qAdd (qAdd (memQuad f a) carry) carry = memQuad f a := by
    funext i j
    simp only [qAdd]
    cases memQuad f a i j <;> cases carry i j <;> rfl
  change ImDimLe (qAdd (qAdd (memQuad f a) carry) carry) _ at hsum
  rw [he] at hsum
  apply Nat.le_of_not_gt
  intro h
  exact final_rank (imDimLe_mono (by omega) hsum)


/-- Reads at a permanent output write of versions created in the window
by a nonmultiplication instruction. -/
noncomputable def terminalDerivedReads (outs : List Nat) (m : Mem)
    (written : List Nat) (direct : Nat → Bool) : List Inst → List (Nat × QuadForm)
  | [] => []
  | i :: tail =>
    (stepReads m (instSrcs i)).filter (fun p =>
      outs.contains (instDst i) && !(tail.map instDst).contains (instDst i) &&
      written.contains p.1 && !direct p.1) ++
      match stepInst m 0 i with
      | none => []
      | some (next, _) =>
        terminalDerivedReads outs next (instDst i :: written) (advanceDirect direct i) tail

private theorem three_filters {α : Type} (xs : List α) (written direct terminal tier : α → Bool)
    (h : ∀ x, direct x = true → written x = true) :
    ((xs.filter fun x => !written x).filter tier).length +
      ((xs.filter direct).filter tier).length +
      ((xs.filter fun x => terminal x && written x && !direct x).filter tier).length ≤
      (xs.filter tier).length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x
    cases hw : written x <;> cases hd : direct x <;> cases hf : terminal x <;>
      cases ht : tier x <;> simp_all <;> omega

/-- The three categories of reads use distinct occurrences even when a value
is copied to the same address later in the window. -/
theorem carry_fresh_terminal_le (outs : List Nat) (ops : List Inst) (m : Mem)
    (written : List Nat) (direct select : Nat → Bool)
    (h : ∀ a, direct a = true → a ∈ written) :
    ((carryOperandReads m written ops).filter fun p => select p.1).length +
      ((freshReads m direct ops).filter fun p => select p.1).length +
      ((terminalDerivedReads outs m written direct ops).filter fun p => select p.1).length ≤
      ((operandReads m ops).filter fun p => select p.1).length := by
  induction ops generalizing m written direct with
  | nil => simp [carryOperandReads, freshReads, terminalDerivedReads, operandReads]
  | cons i tail ih =>
    have hstep := three_filters (stepReads m (instSrcs i))
      (fun p => written.contains p.1) (fun p => direct p.1)
      (fun _ => outs.contains (instDst i) && !(tail.map instDst).contains (instDst i))
      (fun p => select p.1) (fun p hp => by simp [h p.1 hp])
    simp only [carryOperandReads, freshReads, terminalDerivedReads, operandReads,
      List.filter_append, List.length_append]
    cases hs : stepInst m 0 i with
    | none => simpa using hstep
    | some result =>
      obtain ⟨next, c⟩ := result
      have hd : ∀ a, advanceDirect direct i a = true → a ∈ instDst i :: written := by
        intro a ha
        by_cases he : a = instDst i
        · simp [he]
        · rw [advanceDirect, ite_eq_right he] at ha
          exact List.mem_cons_of_mem _ (h a ha)
      have ht := ih next _ _ hd
      dsimp only
      omega

end Matmul4x4.Proofs.ResidualRanks
