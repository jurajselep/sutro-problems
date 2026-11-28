import Matmul4x4.Proofs.TwoFinalCuts

/- The interval algebra and port injection build on attempt 424. -/

namespace Matmul4x4.Proofs.SlicedFinalCuts

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.FourUse

/-- Addresses whose entry values supply operand ports or survive to a requested endpoint. -/
def entering (keep : List Nat) : List Inst → List Nat
  | [] => keep
  | i :: tail => instSrcs i ++ (entering keep tail).filter (· != instDst i)

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private def Tracked (qs : List QuadForm) (gs : List LinVec) (q r : QuadForm) :=
  InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem trackedFresh {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : ImInSpan gs q) : Tracked qs gs q qZero := by
  refine ⟨inSpan_zero quadXorMod _, ?_⟩
  have hz : qAdd q qZero = q := by funext i j; exact bxor_false (q i j)
  exact hz.symm ▸ h

private theorem trackedEntry {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : InSpan quadXorMod qs q) : Tracked qs gs q q := by
  refine ⟨h, ?_⟩
  have hz : qAdd q q = qZero := by funext i j; exact bxor_self (q i j)
  rw [hz]
  intro i
  exact inSpan_zero linXorMod _

private theorem trackedAdd {qs : List QuadForm} {gs : List LinVec} {u v r s : QuadForm}
    (hu : Tracked qs gs u r) (hv : Tracked qs gs v s) :
    Tracked qs gs (qAdd u v) (qAdd r s) := by
  refine ⟨inSpan_add quadXorMod _ hu.1 hv.1, ?_⟩
  have he : qAdd (qAdd u v) (qAdd r s) = qAdd (qAdd u r) (qAdd v s) := by
    funext i j
    simp only [qAdd]
    cases u i j <;> cases v i j <;> cases r i j <;> cases s i j <;> rfl
  rw [he]
  exact imInSpan_qAdd hu.2 hv.2

private def carryStep (g : Nat → QuadForm) : Inst → Nat → QuadForm
  | .copy d x => fun a => if a = d then g x else g a
  | .add d x y | .sub d x y => fun a => if a = d then qAdd (g x) (g y) else g a
  | .mul d _ _ => fun a => if a = d then qZero else g a

private theorem carryStep_other (g : Nat → QuadForm) (i : Inst) {a : Nat}
    (h : a ≠ instDst i) : carryStep g i a = g a := by
  cases i <;> simp only [instDst] at h <;> simp [carryStep, h]

private def carryRun (g : Nat → QuadForm) : List Inst → Nat → QuadForm
  | [] => g
  | i :: tail => carryRun (carryStep g i) tail

private def entryForm (m : Mem) (a : Nat) : QuadForm :=
  match memGet m a with
  | some v => qOfPoly v
  | none => qZero

private def isMul : Inst → Bool
  | .mul .. => true
  | _ => false

private def retain (i : Inst) (xs : List Nat) : List Nat :=
  xs.filter (· != instDst i)

/-- The two lists request the linear and quadratic components, respectively. -/
private def needs (linear quadratic : List Nat) : List Inst → List Nat × List Nat
  | [] => (linear, quadratic)
  | i :: tail =>
    let (ls, qs) := needs linear quadratic tail
    ( (if (instDst i ∈ ls ∧ isMul i = false) ∨ (instDst i ∈ qs ∧ isMul i = true)
        then instSrcs i else []) ++ retain i ls,
      (if instDst i ∈ qs ∧ isMul i = false then instSrcs i else []) ++ retain i qs )

private theorem replay {qs : List QuadForm} {gs : List LinVec} (ls rq : List Nat)
    (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (g : Nat → QuadForm)
    (hl : ∀ a v, a ∈ (needs ls rq ops).1 → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v))
    (hq : ∀ a v, a ∈ (needs ls rq ops).2 → memGet m a = some v →
      Tracked qs gs (qOfPoly v) (g a)) :
    (∀ a v, a ∈ ls → memGet f a = some v → InSpan linXorMod gs (lOfPoly v)) ∧
    (∀ a v, a ∈ rq → memGet f a = some v →
      Tracked qs gs (qOfPoly v) (carryRun g ops a)) := by
  induction ops generalizing m c g with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact ⟨hl, hq⟩
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some res =>
      obtain ⟨n,d⟩ := res
      rw [hs] at hr
      have readL (h : (instDst i ∈ (needs ls rq tail).1 ∧ isMul i = false) ∨
                    (instDst i ∈ (needs ls rq tail).2 ∧ isMul i = true))
          (a v) (ha : a ∈ instSrcs i) (hv : memGet m a = some v) :=
        hl a v (by simp [needs, h, ha]) hv
      have readQ (h : instDst i ∈ (needs ls rq tail).2 ∧ isMul i = false)
          (a v) (ha : a ∈ instSrcs i) (hv : memGet m a = some v) :=
        hq a v (by simp [needs, h, ha]) hv
      change _ ∧ (∀ a v, a ∈ rq → memGet f a = some v →
        Tracked qs gs (qOfPoly v) (carryRun (carryStep g i) tail a))
      apply ih hr (stepInst_preserves_validDeg hd hs) (carryStep g i)
      · intro a v ha hv
        by_cases hw : a = instDst i
        · subst a
          cases i with
          | copy dst src =>
            obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            exact readL (Or.inl ⟨ha,rfl⟩) src w (by simp [instSrcs]) hw
          | add dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_add_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [lOfPoly_polyAdd]
            exact inSpan_add linXorMod _
              (readL (Or.inl ⟨ha,rfl⟩) x u (by simp [instSrcs]) hu)
              (readL (Or.inl ⟨ha,rfl⟩) y w (by simp [instSrcs]) hw)
          | sub dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_sub_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [lOfPoly_polySub]
            exact inSpan_add linXorMod _
              (readL (Or.inl ⟨ha,rfl⟩) x u (by simp [instSrcs]) hu)
              (readL (Or.inl ⟨ha,rfl⟩) y w (by simp [instSrcs]) hw)
          | mul dst x y =>
            obtain ⟨u,w,prod,hu,hw,hmul,rfl⟩ := stepInst_mul_inv hs
            obtain ⟨_,hz,_,_⟩ := polyMulChecked_props (hd x u hu) (hd y w hw) hmul
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [hz]
            exact inSpan_zero linXorMod _
        · exact hl a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)
      · intro a v ha hv
        by_cases hw : a = instDst i
        · subst a
          cases i with
          | copy dst src =>
            obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            simpa [carryStep, instDst] using readQ ⟨ha,rfl⟩ src w (by simp [instSrcs]) hw
          | add dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_add_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            simp only [qOfPoly_polyAdd, carryStep, instDst]
            exact trackedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)
          | sub dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_sub_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            simp only [qOfPoly_polySub, carryStep, instDst]
            exact trackedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)
          | mul dst x y =>
            obtain ⟨u,w,prod,hu,hw,hmul,rfl⟩ := stepInst_mul_inv hs
            obtain ⟨_,_,hqw,_⟩ := polyMulChecked_props (hd x u hu) (hd y w hw) hmul
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            simp only [hqw, carryStep, instDst]
            apply trackedFresh
            intro r
            rw [iota_wedge]
            exact inSpan_add linXorMod _
              (inSpan_vScale gs _ (readL (Or.inr ⟨ha,rfl⟩) y w (by simp [instSrcs]) hw))
              (inSpan_vScale gs _ (readL (Or.inr ⟨ha,rfl⟩) x u (by simp [instSrcs]) hu))
        · rw [carryStep_other g i hw]
          exact hq a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)

private theorem expectedQuad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

/-- Only outputs whose last write is in the interval contribute to its demand. -/
noncomputable def targets (select : Fin 16 → Bool) (p : Program) (ops suffix : List Inst) : List (Fin 16) :=
  (unwrittenOutIdxs p.outputs suffix).filter
    (fun idx => select idx && decide (nthDef 0 p.outputs idx.val ∈ ops.map instDst))

private def distinct : List Nat → List Nat
  | [] => []
  | a :: tail => if a ∈ tail then distinct tail else a :: distinct tail

private theorem mem_distinct {a : Nat} (xs : List Nat) : a ∈ distinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases hb : b ∈ xs
    · simp [distinct, hb, ih]
      exact fun he => he.symm ▸ hb
    · simp [distinct, hb, ih]

private theorem distinct_nodup (xs : List Nat) : NoDup (distinct xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simpa [distinct, ha] using ih
    · simp only [distinct, ite_eq_right ha, NoDup, mem_distinct]
      exact ⟨ha, ih⟩


private theorem needs_subset (ls qs : List Nat) (ops : List Inst) {a : Nat} :
    (a ∈ (needs ls qs ops).1 ∨ a ∈ (needs ls qs ops).2) →
      a ∈ entering (ls ++ qs) ops := by
  induction ops with
  | nil => simp [needs, entering]
  | cons i tail ih =>
    simp only [needs, entering, List.mem_append, retain, List.mem_filter]
    intro h
    rcases h with (h | ⟨h,hn⟩) | (h | ⟨h,hn⟩)
    · left
      split at h <;> simp_all
    · exact Or.inr ⟨ih (Or.inl h),hn⟩
    · left
      split at h <;> simp_all
    · exact Or.inr ⟨ih (Or.inr h),hn⟩

private theorem entering_subset (keep : List Nat) (ops : List Inst) {a : Nat}
    (ha : a ∈ entering keep ops) :
    a ∈ entering [] ops ∨ (a ∈ keep ∧ a ∉ ops.map instDst) := by
  induction ops with
  | nil => exact Or.inr ⟨ha, by simp⟩
  | cons i tail ih =>
    rw [entering, List.mem_append] at ha
    rcases ha with hs | hs
    · exact Or.inl (List.mem_append_left _ hs)
    · obtain ⟨ht, hn⟩ := List.mem_filter.mp hs
      rcases ih ht with hh | ⟨hk, hnt⟩
      · exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hh, hn⟩))
      · exact Or.inr ⟨hk, by simpa using And.intro hn hnt⟩

private noncomputable def targetAddresses (select : Fin 16 → Bool) (p : Program) (ops suffix : List Inst) : List Nat :=
  (targets select p ops suffix).map (fun idx => nthDef 0 p.outputs idx.val)

private noncomputable def addresses (select : Fin 16 → Bool) (p : Program) (ops suffix : List Inst) :
    List Nat × List Nat :=
  let (ls,qs) := needs [] (targetAddresses select p ops suffix) ops
  (distinct ls, distinct qs)

private theorem isEntry {select : Fin 16 → Bool} {p : Program} {ops suffix : List Inst} {a : Nat}
    (ha : a ∈ (addresses select p ops suffix).1 ∨ a ∈ (addresses select p ops suffix).2) :
    a ∈ entering [] ops := by
  simp only [addresses, mem_distinct] at ha
  have h := needs_subset [] (targetAddresses select p ops suffix) ops ha
  rcases entering_subset _ _ h with he | ⟨hk, hn⟩
  · exact he
  · simp only [List.nil_append, targetAddresses, List.mem_map] at hk
    obtain ⟨idx, hi, rfl⟩ := hk
    have hwrite := (List.mem_filter.mp hi).2
    cases hsel : select idx with
    | false => simp [hsel] at hwrite
    | true => exact False.elim (hn (of_decide_eq_true (by simpa [hsel] using hwrite)))

noncomputable def entryQuads (select : Fin 16 → Bool) (p : Program) (m : Mem) (ops suffix : List Inst) : List QuadForm :=
  ((myFilterMap (memGet m) (addresses select p ops suffix).2).map qOfPoly).filter
    (fun q => decide (q ≠ qZero))

noncomputable def entryLinears (select : Fin 16 → Bool) (p : Program) (m : Mem) (ops suffix : List Inst) : List LinVec :=
  ((myFilterMap (memGet m) (addresses select p ops suffix).1).map lOfPoly).filter
    (fun l => decide (l ≠ vZero))

private theorem interval_tracked (select : Fin 16 → Bool) {p : Program} {m n f : Mem} {c d cf : Nat}
    (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∀ idx ∈ targets select p ops suffix,
      Tracked (entryQuads select p m ops suffix) (entryLinears select p m ops suffix) (cOutIdx idx)
        (carryRun (entryForm m) ops (nthDef 0 p.outputs idx.val)) := by
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  intro idx hi
  obtain ⟨hfinal, _⟩ := List.mem_filter.mp hi
  have habsent := of_decide_eq_true (List.mem_filter.mp hfinal).2
  have hv := hout idx.val (by rw [hlen, expectedMatmulOutputs4_len]; exact idx.isLt)
  rw [runOps_not_dst_eq suffix ht habsent] at hv
  rw [← expectedQuad idx]
  have h := replay (qs := entryQuads select p m ops suffix) (gs := entryLinears select p m ops suffix)
    [] (targetAddresses select p ops suffix) ops hr hd (entryForm m)
    (by
      intro a v ha hm
      by_cases hz : lOfPoly v = vZero
      · rw [hz]; exact inSpan_zero linXorMod _
      · have haddr : a ∈ (addresses select p ops suffix).1 := (mem_distinct _).mpr ha
        have hmem := mem_myFilterMap_of _ haddr hm
        exact inSpan_mem linXorMod _ (List.mem_filter.mpr
          ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩))
    (by
      intro a v ha hm
      have he : entryForm m a = qOfPoly v := by simp [entryForm, hm]
      rw [he]
      apply trackedEntry
      by_cases hz : qOfPoly v = qZero
      · rw [hz]; exact inSpan_zero quadXorMod _
      · have haddr : a ∈ (addresses select p ops suffix).2 := (mem_distinct _).mpr ha
        have hmem := mem_myFilterMap_of _ haddr hm
        exact inSpan_mem quadXorMod _ (List.mem_filter.mpr
          ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩))
  exact h.2 _ _ (List.mem_map_of_mem hi) hv

theorem interval_span (select : Fin 16 → Bool) {p : Program} {m n f : Mem} {c d cf : Nat}
    (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∀ idx ∈ targets select p ops suffix,
      Mixed (entryQuads select p m ops suffix) (entryLinears select p m ops suffix) (cOutIdx idx) := by
  intro idx hi
  have h := interval_tracked select ops suffix hr ht hd hc idx hi
  exact ⟨_, h.1, h.2⟩

/-- Subtract the portion propagated from the start of the interval through
    copies, additions and subtractions. A multiplication resets this portion. -/
def residualQuad (p : Program) (m : Mem) (ops : List Inst) (idx : Fin 16) : QuadForm :=
  qAdd (cOutIdx idx) (carryRun (entryForm m) ops (nthDef 0 p.outputs idx.val))

private noncomputable def qualifies (P : Poly → Prop) (S : Nat) (m : Mem) (a : Nat) : Bool :=
  match memGet m a with
  | none => false
  | some v => decide (S < a ∧ P v)

private theorem matches_count (P : Poly → Prop) (S : Nat) (m : Mem) (xs : List Nat) :
    (xs.filter (qualifies P S m)).length = readPredCount P S m xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons, readPredCount, sumList_cons] at ih ⊢
    cases h : memGet m a with
    | none => simp [qualifies, h, ih]
    | some v =>
      by_cases hp : S < a ∧ P v <;> simp [qualifies, h, hp, ih, b2n, Nat.add_comm]

private theorem entry_addresses_charge (P : Poly → Prop) (S : Nat) (ops : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (xs : List Nat) (hnd : NoDup xs)
    (hxs : ∀ a ∈ xs, a ∈ entering [] ops ∧ qualifies P S m a = true) :
    xs.length ≤ traceCount P S m ops := by
  induction ops generalizing m c xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons a rest => exact False.elim (by simpa [entering] using (hxs a (by simp)).1)
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some res =>
      obtain ⟨n,d⟩ := res
      rw [hs] at hr
      let first (a : Nat) := decide (a ∈ instSrcs i)
      let hit := xs.filter first
      let miss := xs.filter (fun a => !(first a))
      have hpart : xs.length = hit.length + miss.length :=
        filter_partition_length _ _ xs (by simp)
      have hhit : hit.length ≤ readPredCount P S m (instSrcs i) := by
        rw [← matches_count]
        apply noDup_sublist_le 0 (noDup_filter _ hnd)
        intro a ha
        obtain ⟨hx, hh⟩ := List.mem_filter.mp ha
        exact List.mem_filter.mpr ⟨of_decide_eq_true hh, (hxs a hx).2⟩
      have hmiss : miss.length ≤ traceCount P S n tail := by
        apply ih hr miss (noDup_filter _ hnd)
        intro a ha
        obtain ⟨hx, hm⟩ := List.mem_filter.mp ha
        obtain ⟨he, hp⟩ := hxs a hx
        have hn : a ∉ instSrcs i := by simpa [first] using hm
        rw [entering, List.mem_append, or_iff_right hn] at he
        obtain ⟨ht, hne⟩ := List.mem_filter.mp he
        have hne' : a ≠ instDst i := by simpa using hne
        unfold qualifies at hp ⊢
        rw [stepInst_other_eq hs hne']
        exact ⟨ht, hp⟩
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0]
      omega

private noncomputable def freeLinear (S : Nat) (m : Mem) (a : Nat) : Bool :=
  match memGet m a with
  | none => false
  | some v => decide (lOfPoly v ≠ vZero ∧ (a ≤ S ∨ isQNonZero v))

/-- Linear components available from cheap entries or from quadratic-nonzero reads. -/
noncomputable def unchargedLinears (S : Nat) (select : Fin 16 → Bool) (p : Program) (m : Mem) (ops suffix : List Inst) : Nat :=
  ((addresses select p ops suffix).1.filter (freeLinear S m)).length

private noncomputable def paidAddresses (S : Nat) (select : Fin 16 → Bool) (p : Program)
    (m : Mem) (ops suffix : List Inst) : List Nat :=
  (addresses select p ops suffix).1.filter (qualifies isQZero S m)

/-- An expensive quadratic-free port is charged only for a distinct needed entry address. -/
noncomputable def paidLinears (S : Nat) (select : Fin 16 → Bool) (p : Program)
    (m : Mem) (ops suffix : List Inst) : Nat :=
  (paidAddresses S select p m ops suffix).length

private theorem paidAddresses_nodup (S : Nat) (select : Fin 16 → Bool) (p : Program)
    (m : Mem) (ops suffix : List Inst) : NoDup (paidAddresses S select p m ops suffix) :=
  noDup_filter _ (distinct_nodup _)

private theorem paidAddresses_entry {S : Nat} {select : Fin 16 → Bool} {p : Program}
    {m : Mem} {ops suffix : List Inst} {a : Nat}
    (ha : a ∈ paidAddresses S select p m ops suffix) :
    a ∈ entering [] ops ∧ qualifies isQZero S m a = true := by
  obtain ⟨hx, hm⟩ := List.mem_filter.mp ha
  exact ⟨isEntry (Or.inl hx), hm⟩

private theorem linear_inventory (S : Nat) (m : Mem) (xs : List Nat) :
    (((myFilterMap (memGet m) xs).map lOfPoly).filter (fun l => decide (l ≠ vZero))).length ≤
      (xs.filter (freeLinear S m)).length + (xs.filter (qualifies isQZero S m)).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    cases h : memGet m a with
    | none => simpa [myFilterMap, freeLinear, qualifies, h] using ih
    | some v =>
      by_cases hl : lOfPoly v = vZero <;>
        by_cases ha : a ≤ S <;>
        by_cases hq : qOfPoly v = qZero <;>
        simp [myFilterMap, freeLinear, qualifies, h, hl, ha, hq, isQZero, isQNonZero,
          Nat.not_lt.mpr, Nat.lt_of_not_ge] at * <;> omega

theorem paidLinears_le (S : Nat) (select : Fin 16 → Bool) (p : Program) (ops suffix : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf)) :
    paidLinears S select p m ops suffix ≤ traceCount isQZero S m ops := by
  apply entry_addresses_charge isQZero S ops hr
  · exact paidAddresses_nodup S select p m ops suffix
  · exact fun _ ha => paidAddresses_entry ha

private def Rectangle (ts : List (Fin 16)) (q k : Nat) : Prop :=
  ∃ rows cols : List Nat, rows.length ≤ 4 ∧ cols.length ≤ 4 ∧
    NoDup rows ∧ NoDup cols ∧ (∀ i ∈ rows, i < 4) ∧ (∀ j ∈ cols, j < 4) ∧
    ts.length ≤ q + (targetPairs ts rows cols).length ∧
    4 * rows.length + 4 * cols.length ≤ k

/-- Minimum linear dimension permitted by the output support and the entering quadratic budget. -/
noncomputable def shapeFloor (ts : List (Fin 16)) (q : Nat) : Nat :=
  ((List.range 33).filter (fun k => decide (Rectangle ts q k))).foldr min 32

private theorem fold_min_le {xs : List Nat} {k : Nat} (hk : k ∈ xs) :
    xs.foldr min 32 ≤ k := by
  induction xs with
  | nil => cases hk
  | cons a xs ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

private theorem shape_floor_le {ts : List (Fin 16)} {q k : Nat}
    (h : Rectangle ts q k) : shapeFloor ts q ≤ k := by
  obtain ⟨rows,cols,hr,hc,hnr,hnc,hri,hci,hcount,hk⟩ := h
  let d := 4 * rows.length + 4 * cols.length
  have hmem : d ∈ (List.range 33).filter (fun k => decide (Rectangle ts q k)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [d]; omega), decide_eq_true
      ⟨rows,cols,hr,hc,hnr,hnc,hri,hci,hcount,Nat.le_refl _⟩⟩
  exact Nat.le_trans (fold_min_le hmem) hk

/-- High quadratic-free linear entries required by the outputs of the interval. -/
noncomputable def demand (S : Nat) (select : Fin 16 → Bool) (p : Program) (m : Mem) (ops suffix : List Inst) : Nat :=
  shapeFloor (targets select p ops suffix) (entryQuads select p m ops suffix).length -
    unchargedLinears S select p m ops suffix

theorem interval_demand_le (select : Fin 16 → Bool) {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    demand S select p m ops suffix ≤ paidLinears S select p m ops suffix := by
  have hnd : NoDup (targets select p ops suffix) := noDup_filter _ (noDup_filter _ (noDup_finList 16))
  have hspan := interval_span select ops suffix hr ht hd hc
  have hfloor := shape_floor_le
    (loomis_whitney_target_quotient _ _ _ hnd hspan : Rectangle _ _ _)
  have hinv := linear_inventory S m (addresses select p ops suffix).1
  change (entryLinears select p m ops suffix).length ≤
      unchargedLinears S select p m ops suffix + paidLinears S select p m ops suffix at hinv
  unfold demand
  omega

private theorem nodup_append_of_disjoint (xs ys : List Nat)
    (hx : NoDup xs) (hy : NoDup ys) (hd : ∀ a ∈ ys, a ∉ xs) : NoDup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    refine ⟨?_, ih hx.2 (fun b hb hm => hd b hb (List.mem_cons_of_mem _ hm))⟩
    change a ∉ xs ++ ys
    rw [List.mem_append]
    exact fun h => h.elim hx.1 (fun ha => hd a ha (by simp))

private noncomputable def overlap (xs ys : List Nat) : Nat :=
  (ys.filter (fun a => decide (a ∈ xs))).length

/-- Two output selections can be combined after paying for all shared charged entries. -/
noncomputable def pairedDemand (S : Nat) (left right : Fin 16 → Bool) (p : Program)
    (m : Mem) (ops suffix : List Inst) : Nat :=
  max (max (demand S left p m ops suffix) (demand S right p m ops suffix))
    (demand S left p m ops suffix + demand S right p m ops suffix -
      overlap (paidAddresses S left p m ops suffix) (paidAddresses S right p m ops suffix))

theorem interval_pairedDemand_le (left right : Fin 16 → Bool)
    {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    pairedDemand S left right p m ops suffix ≤ traceCount isQZero S m ops := by
  let xs := paidAddresses S left p m ops suffix
  let ys := paidAddresses S right p m ops suffix
  let fresh := ys.filter (fun a => decide (a ∉ xs))
  have hpart : ys.length = overlap xs ys + fresh.length := by
    exact filter_partition_length _ _ ys (by
      intro a _
      by_cases h : a ∈ xs <;> simp [h])
  have hnd : NoDup (xs ++ fresh) :=
    nodup_append_of_disjoint xs fresh (paidAddresses_nodup _ _ _ _ _ _)
      (noDup_filter _ (paidAddresses_nodup _ _ _ _ _ _))
      (fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2)
  have hcharge := entry_addresses_charge isQZero S ops hr (xs ++ fresh) hnd (by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact paidAddresses_entry h
    · exact paidAddresses_entry (List.mem_filter.mp (show a ∈ fresh from h)).1)
  rw [List.length_append] at hcharge
  have hl : demand S left p m ops suffix ≤ xs.length :=
    interval_demand_le left S ops suffix hr ht hd hc
  have hr' : demand S right p m ops suffix ≤ ys.length :=
    interval_demand_le right S ops suffix hr ht hd hc
  unfold pairedDemand
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨?_,?_⟩,?_⟩
  · exact Nat.le_trans hl (paidLinears_le S left p ops suffix hr)
  · exact Nat.le_trans hr' (paidLinears_le S right p ops suffix hr)
  · change demand S left p m ops suffix + demand S right p m ops suffix -
        overlap xs ys ≤ _
    omega

/-- For any two distinct permanent-write ordinals, add the three interval bounds.
    Each interval may choose two output selections and deduct their shared charged
    entries. The intervals themselves contain disjoint sets of operand ports. -/
theorem permanent_pair_demand (p : Program) (hv : ValidMatmul4x4 p)
    (S a b : Nat)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    let init := List.zip p.inputs (symbolicInputs 4)
    ∃ pre mid tail m n c d,
      p.ops = pre ++ mid ++ tail ∧
      (unwrittenOutIdxs p.outputs (mid ++ tail)).length = a ∧
      (unwrittenOutIdxs p.outputs tail).length = b ∧
      runOps init 0 pre = some (m,c) ∧
      runOps m c mid = some (n,d) ∧
      ∀ preLeft preRight midLeft midRight tailLeft tailRight : Fin 16 → Bool,
        pairedDemand S preLeft preRight p init pre (mid ++ tail) +
          pairedDemand S midLeft midRight p m mid tail +
          pairedDemand S tailLeft tailRight p n tail [] ≤ traceCount isQZero S init p.ops := by
  dsimp only
  obtain ⟨_, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  obtain ⟨pre,mid,tail,he,h₁,h₂⟩ := TwoFinalCuts.split_after_permanent_pair p hr hc ha hab hb
  rw [he,List.append_assoc] at hr
  obtain ⟨m,c,hpre,hrest⟩ := runOps_append pre (mid ++ tail) hr
  obtain ⟨n,d,hmid,htail⟩ := runOps_append mid tail hrest
  have hinit := fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1
  have hd₁ := runOps_preserves_validDeg pre hpre hinit
  have hd₂ := runOps_preserves_validDeg mid hmid hd₁
  have hsum₁ := traceCount_append isQZero S pre (mid ++ tail) hpre hrest
  have hsum₂ := traceCount_append isQZero S mid tail hmid htail
  refine ⟨pre,mid,tail,m,n,c,d,he,h₁,h₂,hpre,hmid,?_⟩
  intro preLeft preRight midLeft midRight tailLeft tailRight
  have hneed₁ := interval_pairedDemand_le preLeft preRight S pre (mid ++ tail) hpre hrest hinit hc
  have hneed₂ := interval_pairedDemand_le midLeft midRight S mid tail hmid htail hd₁ hc
  have hneed₃ := interval_pairedDemand_le tailLeft tailRight S tail [] htail (by simp [runOps]) hd₂ hc
  rw [he,List.append_assoc,hsum₁,hsum₂]
  omega


/-- A witness selects an output and a binary combination of its rows. -/
abbrev RowWitness := Fin 16 × List (Fin 32)

private def singleton (idx : Fin 16) : Fin 16 → Bool := fun j => j == idx

def contractRows (q : QuadForm) : List (Fin 32) → LinVec
  | [] => vZero
  | row :: rows => vAdd (iota q row) (contractRows q rows)

private theorem contract_inSpan {ls : List LinVec} {q : QuadForm}
    (h : ImInSpan ls q) (rows : List (Fin 32)) :
    InSpan linXorMod ls (contractRows q rows) := by
  induction rows with
  | nil => exact inSpan_zero linXorMod ls
  | cons row rows ih => exact inSpan_add linXorMod ls (h row) ih

private noncomputable def pooledAddresses (ws : List RowWitness) (p : Program)
    (ops suffix : List Inst) : List Nat :=
  distinct (ws.flatMap fun w => (addresses (singleton w.1) p ops suffix).1)

/-- Deduplicated costly linear entries across all the selected output slices. -/
noncomputable def witnessPaid (S : Nat) (ws : List RowWitness) (p : Program)
    (m : Mem) (ops suffix : List Inst) : List Nat :=
  (pooledAddresses ws p ops suffix).filter (qualifies isQZero S m)

private def getLinear (m : Mem) (a : Nat) : Option LinVec := (memGet m a).map lOfPoly

private def signatures : XorMod (Nat → Bool) where
  zero := fun _ => false
  add x y := fun j => bxor (x j) (y j)
  add_zero x := by funext j; exact bxor_false _
  zero_add x := by funext j; exact false_bxor _
  add_comm x y := by funext j; exact bxor_comm _ _
  add_assoc x y z := by funext j; exact bxor_assoc _ _ _
  add_self x := by funext j; exact bxor_self _

private theorem span_signatures (encode : LinVec → Nat → Bool)
    (hz : encode vZero = signatures.zero)
    (ha : ∀ x y, encode (vAdd x y) = signatures.add (encode x) (encode y))
    (ls : List LinVec) (gs : List (Nat → Bool))
    (hgs : ∀ x ∈ ls, InSpan signatures gs (encode x)) {x : LinVec}
    (hx : InSpan linXorMod ls x) : InSpan signatures gs (encode x) := by
  obtain ⟨mask, hmask, rfl⟩ := hx
  induction ls generalizing mask with
  | nil =>
    change InSpan signatures gs (encode vZero)
    rw [hz]
    exact inSpan_zero signatures gs
  | cons u ls ih =>
    simp only [comb]
    have hhalf : mask / 2 < pow2 ls.length := by
      simp only [List.length_cons, pow2_succ] at hmask
      omega
    have ht := ih (fun v hv => hgs v (List.mem_cons_of_mem _ hv)) (mask / 2) hhalf
    split
    · change InSpan signatures gs (encode (vAdd u (comb linXorMod ls (mask / 2))))
      rw [ha]
      exact inSpan_add signatures gs (hgs u (by simp)) ht
    · exact ht

private theorem filterMap_mem_source {A B : Type} (f : A → Option B) (as : List A)
    {b : B} (h : b ∈ myFilterMap f as) : ∃ a ∈ as, f a = some b := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    cases hf : f a with
    | none =>
      obtain ⟨a', hm, he⟩ := ih (by simpa [myFilterMap, hf] using h)
      exact ⟨a', List.mem_cons_of_mem _ hm, he⟩
    | some x =>
      have hm : b ∈ x :: myFilterMap f as := by simpa [myFilterMap, hf] using h
      rcases List.mem_cons.mp hm with rfl | h
      · exact ⟨a, by simp, hf⟩
      · obtain ⟨a', hm, he⟩ := ih h
        exact ⟨a', List.mem_cons_of_mem _ hm, he⟩

private theorem nthDef_at {A : Type} (d : A) (xs : List A) (i : Nat)
    (hi : i < xs.length) : nthDef d xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ n =>
      exact ih n (by simpa using hi)

/-- The evaluations annihilate the uncharged entering linears and distinguish
    the surviving contracted rows. One paid address can supply at most one
    independent signature, even when it feeds several of the output slices. -/
def RowCertificate (S : Nat) (ws : List RowWitness) (eval : Nat → LinVec → Bool)
    (p : Program) (m : Mem) (ops suffix : List Inst) : Prop :=
  (∀ w ∈ ws, w.1 ∈ targets (singleton w.1) p ops suffix) ∧
  (∀ j, eval j vZero = false) ∧
  (∀ j x y, eval j (vAdd x y) = bxor (eval j x) (eval j y)) ∧
  (∀ a ∈ pooledAddresses ws p ops suffix, ∀ v, memGet m a = some v →
    (a ≤ S ∨ isQNonZero v) → ∀ j, eval j (lOfPoly v) = false) ∧
  (∀ i j (hi : i < ws.length), j < ws.length →
    let w := ws[i]
    eval j (contractRows (residualQuad p m ops w.1) w.2) = (i == j))

theorem interval_rowCertificate_le {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (ops suffix : List Inst)
    (hr : runOps m c ops = some (n,d)) (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (ws : List RowWitness) (eval : Nat → LinVec → Bool)
    (cert : RowCertificate S ws eval p m ops suffix) :
    ws.length ≤ (witnessPaid S ws p m ops suffix).length ∧
    (witnessPaid S ws p m ops suffix).length ≤ traceCount isQZero S m ops := by
  obtain ⟨hfinal, hzero, hadd, hfree, hpiv⟩ := cert
  let encode (v : LinVec) (j : Nat) := eval j v
  let paid := witnessPaid S ws p m ops suffix
  let gs := (myFilterMap (getLinear m) paid).map encode
  let contract (w : RowWitness) := contractRows (residualQuad p m ops w.1) w.2
  let vs := ws.map (fun w => encode (contract w))
  have hpooled (w : RowWitness) (hw : w ∈ ws) {a : Nat}
      (ha : a ∈ (addresses (singleton w.1) p ops suffix).1) :
      a ∈ pooledAddresses ws p ops suffix :=
    (mem_distinct _).2 (List.mem_flatMap.mpr ⟨w, hw, ha⟩)
  have hspan (w : RowWitness) (hw : w ∈ ws) :
      InSpan signatures gs (encode (contract w)) := by
    have hs := interval_tracked (singleton w.1) ops suffix hr ht hd hc _ (hfinal w hw)
    have hl := contract_inSpan hs.2 w.2
    apply span_signatures encode (funext hzero) (fun x y => funext (fun j => hadd j x y))
      _ gs _ hl
    intro x hx
    have hm := List.mem_map.mp (List.mem_filter.mp hx).1
    obtain ⟨v, hv, rfl⟩ := hm
    obtain ⟨a, ha, hmem⟩ := filterMap_mem_source _ _ hv
    by_cases hp : a ≤ S ∨ isQNonZero v
    · have he : encode (lOfPoly v) = signatures.zero :=
        funext (hfree a (hpooled w hw ha) v hmem hp)
      rw [he]
      exact inSpan_zero signatures gs
    · have hpaid : a ∈ paid := by
        apply List.mem_filter.mpr
        refine ⟨hpooled w hw ha, ?_⟩
        rcases not_or.mp hp with ⟨ha', hq⟩
        simp [qualifies, hmem, Nat.lt_of_not_ge ha', isQZero, isQNonZero] at hq ⊢
        exact hq
      apply inSpan_mem signatures gs
      exact List.mem_map_of_mem (mem_myFilterMap_of _ hpaid (by simp [getLinear, hmem]))
  constructor
  · have hlen : vs.length ≤ gs.length := by
      apply pivots_le_length signatures gs vs (fun j v => v j)
      · intro j; rfl
      · intro j x y; rfl
      · intro i j hi hj
        have hi' : i < ws.length := by simpa [vs] using hi
        have hj' : j < ws.length := by simpa [vs] using hj
        have hnth : nthDef signatures.zero vs i = encode (contract ws[i]) := by
          rw [nthDef_at _ _ _ hi]
          simp [vs]
        rw [hnth]
        exact hpiv i j hi' hj'
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact hspan w hw
    have hg : gs.length ≤ paid.length := by
      simpa [gs] using myFilterMap_len_le (getLinear m) paid
    exact Nat.le_trans (by simpa [vs] using hlen) hg
  · apply entry_addresses_charge isQZero S ops hr paid
    · exact noDup_filter _ (distinct_nodup _)
    · intro a ha
      obtain ⟨ha, hq⟩ := List.mem_filter.mp ha
      obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp ((mem_distinct _).1 ha)
      exact ⟨isEntry (Or.inl hw), hq⟩

/-- At any two permanent writes, each disjoint interval can take the larger
    of its shape or contracted-row bound. The same split works at every threshold. -/
theorem permanent_pair_rowCertificate (p : Program) (hv : ValidMatmul4x4 p)
    (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    let init := List.zip p.inputs (symbolicInputs 4)
    ∃ pre mid tail m n c d,
      p.ops = pre ++ mid ++ tail ∧
      (unwrittenOutIdxs p.outputs (mid ++ tail)).length = a ∧
      (unwrittenOutIdxs p.outputs tail).length = b ∧
      runOps init 0 pre = some (m,c) ∧
      runOps m c mid = some (n,d) ∧
      ∀ (S : Nat) (ws₁ ws₂ ws₃ : List RowWitness) (eval₁ eval₂ eval₃ : Nat → LinVec → Bool),
        RowCertificate S ws₁ eval₁ p init pre (mid ++ tail) →
        RowCertificate S ws₂ eval₂ p m mid tail →
        RowCertificate S ws₃ eval₃ p n tail [] →
        ∀ preLeft preRight midLeft midRight tailLeft tailRight : Fin 16 → Bool,
          max ws₁.length (pairedDemand S preLeft preRight p init pre (mid ++ tail)) +
            max ws₂.length (pairedDemand S midLeft midRight p m mid tail) +
            max ws₃.length (pairedDemand S tailLeft tailRight p n tail []) ≤
            traceCount isQZero S init p.ops := by
  dsimp only
  obtain ⟨_, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  obtain ⟨pre,mid,tail,he,h₁,h₂⟩ := TwoFinalCuts.split_after_permanent_pair p hr hc ha hab hb
  rw [he,List.append_assoc] at hr
  obtain ⟨m,c,hpre,hrest⟩ := runOps_append pre (mid ++ tail) hr
  obtain ⟨n,d,hmid,htail⟩ := runOps_append mid tail hrest
  have hinit := fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1
  have hd₁ := runOps_preserves_validDeg pre hpre hinit
  have hd₂ := runOps_preserves_validDeg mid hmid hd₁
  refine ⟨pre,mid,tail,m,n,c,d,he,h₁,h₂,hpre,hmid,?_⟩
  intro S ws₁ ws₂ ws₃ eval₁ eval₂ eval₃ hws₁ hws₂ hws₃
    preLeft preRight midLeft midRight tailLeft tailRight
  have h₁ := interval_rowCertificate_le S pre (mid ++ tail) hpre hrest hinit hc ws₁ eval₁ hws₁
  have h₂ := interval_rowCertificate_le S mid tail hmid htail hd₁ hc ws₂ eval₂ hws₂
  have h₃ := interval_rowCertificate_le S tail [] htail (by simp [runOps]) hd₂ hc ws₃ eval₃ hws₃
  rw [he, List.append_assoc, traceCount_append isQZero S pre (mid ++ tail) hpre hrest,
    traceCount_append isQZero S mid tail hmid htail]
  have hpreCount := Nat.max_le.mpr ⟨Nat.le_trans h₁.1 h₁.2,
    interval_pairedDemand_le preLeft preRight S pre (mid ++ tail) hpre hrest hinit hc⟩
  have hmidCount := Nat.max_le.mpr ⟨Nat.le_trans h₂.1 h₂.2,
    interval_pairedDemand_le midLeft midRight S mid tail hmid htail hd₁ hc⟩
  have htailCount := Nat.max_le.mpr ⟨Nat.le_trans h₃.1 h₃.2,
    interval_pairedDemand_le tailLeft tailRight S tail [] htail (by simp [runOps]) hd₂ hc⟩
  omega

end Matmul4x4.Proofs.SlicedFinalCuts
