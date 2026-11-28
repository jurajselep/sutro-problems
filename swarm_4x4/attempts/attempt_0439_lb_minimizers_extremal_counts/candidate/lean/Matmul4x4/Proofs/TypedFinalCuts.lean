import Matmul4x4.Proofs.TwoFinalCuts

namespace Matmul4x4.Proofs.TypedFinalCuts

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.FourUse

/-- Addresses whose entry values supply operand ports or survive to a requested endpoint. -/
def entering (keep : List Nat) : List Inst → List Nat
  | [] => keep
  | i :: tail => instSrcs i ++ (entering keep tail).filter (· != instDst i)

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem mixedOfImage {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : ImInSpan gs q) : Mixed qs gs q := by
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  have hz : qAdd q qZero = q := by funext i j; exact bxor_false (q i j)
  exact hz.symm ▸ h

private theorem mixedOfEntry {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : q ∈ qs) : Mixed qs gs q := by
  refine ⟨q, inSpan_mem quadXorMod _ h, ?_⟩
  have hz : qAdd q q = qZero := by funext i j; exact bxor_self (q i j)
  rw [hz]
  intro i
  exact inSpan_zero linXorMod _

private theorem mixedAdd {qs : List QuadForm} {gs : List LinVec} {u v : QuadForm}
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

private theorem stepSpan {qs : List QuadForm} {gs : List LinVec} {m n : Mem}
    {c d : Nat} {i : Inst} (hs : stepInst m c i = some (n,d))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v))
    {v : Poly} (hv : memGet n (instDst i) = some v) :
    InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v) := by
  cases i with
  | copy dst src =>
    obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hsrc src w (by simp [instSrcs]) hw
  | add dst a b =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    obtain ⟨hla, hqa⟩ := hsrc a u (by simp [instSrcs]) hu
    obtain ⟨hlb, hqb⟩ := hsrc b w (by simp [instSrcs]) hw
    rw [lOfPoly_polyAdd, qOfPoly_polyAdd]
    exact ⟨inSpan_add linXorMod _ hla hlb, mixedAdd hqa hqb⟩
  | sub dst a b =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    obtain ⟨hla, hqa⟩ := hsrc a u (by simp [instSrcs]) hu
    obtain ⟨hlb, hqb⟩ := hsrc b w (by simp [instSrcs]) hw
    rw [lOfPoly_polySub, qOfPoly_polySub]
    exact ⟨inSpan_add linXorMod _ hla hlb, mixedAdd hqa hqb⟩
  | mul dst a b =>
    obtain ⟨u, w, prod, hu, hw, hmul, rfl⟩ := stepInst_mul_inv hs
    obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hd a u hu) (hd b w hw) hmul
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [hlz, hqw]
    refine ⟨inSpan_zero linXorMod _, mixedOfImage (fun r => ?_)⟩
    rw [iota_wedge]
    exact inSpan_add linXorMod _
      (inSpan_vScale gs _ (hsrc b w (by simp [instSrcs]) hw).1)
      (inSpan_vScale gs _ (hsrc a u (by simp [instSrcs]) hu).1)

private theorem replay {qs : List QuadForm} {gs : List LinVec} (keep : List Nat)
    (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (he : ∀ a v, a ∈ entering keep ops → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v)) :
    ∀ a v, a ∈ keep → memGet f a = some v → Mixed qs gs (qOfPoly v) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact fun a v ha hv => (he a v ha hv).2
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some res =>
      obtain ⟨n,d⟩ := res
      rw [hs] at hr
      apply ih hr (stepInst_preserves_validDeg hd hs)
      intro a v ha hv
      by_cases hw : a = instDst i
      · subst a
        exact stepSpan hs hd
          (fun a v ha hv => he a v (List.mem_append_left _ ha) hv) hv
      · rw [stepInst_other_eq hs hw] at hv
        apply he a v _ hv
        rw [entering, List.mem_append, List.mem_filter]
        exact Or.inr ⟨ha, by simp [hw]⟩

private theorem expectedQuad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

/-- Only outputs whose last write is in the interval contribute to its demand. -/
noncomputable def targets (p : Program) (ops suffix : List Inst) : List (Fin 16) :=
  (unwrittenOutIdxs p.outputs suffix).filter
    (fun idx => decide (nthDef 0 p.outputs idx.val ∈ ops.map instDst))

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

/-- One address contributes at most one version, as all obligations refer to the entry memory. -/
noncomputable def entryValues (m : Mem) (ops : List Inst) : List Poly :=
  myFilterMap (memGet m) (distinct (entering [] ops))

noncomputable def entryQuads (m : Mem) (ops : List Inst) : List QuadForm :=
  ((entryValues m ops).map qOfPoly).filter (fun q => decide (q ≠ qZero))

noncomputable def entryLinears (m : Mem) (ops : List Inst) : List LinVec :=
  ((entryValues m ops).map lOfPoly).filter (fun l => decide (l ≠ vZero))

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

private theorem entry_mem {m : Mem} {ops : List Inst} {a : Nat} {v : Poly}
    (ha : a ∈ entering [] ops) (hv : memGet m a = some v) :
    v ∈ entryValues m ops := by
  exact mem_myFilterMap_of _ ((mem_distinct _).mpr ha) hv

theorem interval_span {p : Program} {m n f : Mem} {c d cf : Nat}
    (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∀ idx ∈ targets p ops suffix,
      ∃ q, InSpan quadXorMod (entryQuads m ops) q ∧
        ImInSpan (entryLinears m ops) (qAdd (cOutIdx idx) q) := by
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  intro idx hi
  obtain ⟨hfinal, hwrite⟩ := List.mem_filter.mp hi
  have habsent := of_decide_eq_true (List.mem_filter.mp hfinal).2
  have hv := hout idx.val (by rw [hlen, expectedMatmulOutputs4_len]; exact idx.isLt)
  rw [runOps_not_dst_eq suffix ht habsent] at hv
  rw [← expectedQuad idx]
  apply replay [nthDef 0 p.outputs idx.val] ops hr hd _ _ _ (by simp) hv
  intro a v ha hm
  have hentry : a ∈ entering [] ops := by
    rcases entering_subset _ _ ha with he | ⟨hk, hn⟩
    · exact he
    · simp only [List.mem_singleton] at hk
      subst a
      exact False.elim (hn (of_decide_eq_true hwrite))
  have hmem := entry_mem hentry hm
  constructor
  · by_cases hz : lOfPoly v = vZero
    · rw [hz]
      exact inSpan_zero linXorMod _
    · exact inSpan_mem linXorMod _ (List.mem_filter.mpr
        ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩)
  · by_cases hz : qOfPoly v = qZero
    · rw [hz]
      exact mixedOfImage (fun _ => inSpan_zero linXorMod _)
    · exact mixedOfEntry (List.mem_filter.mpr
        ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩)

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

/-- Linear components provided by cheap operands or by entering quadratic operands. -/
noncomputable def unchargedLinears (S : Nat) (m : Mem) (ops : List Inst) : Nat :=
  ((distinct (entering [] ops)).filter (freeLinear S m)).length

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

theorem entry_linear_charge (S : Nat) (ops : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf)) :
    (entryLinears m ops).length ≤ unchargedLinears S m ops + traceCount isQZero S m ops := by
  let xs := distinct (entering [] ops)
  let ys := xs.filter (qualifies isQZero S m)
  have hnd : NoDup xs := by
    exact distinct_nodup _
  have hcharge := entry_addresses_charge isQZero S ops hr ys (noDup_filter _ hnd) (by
    intro a ha
    have ⟨hx, hm⟩ := List.mem_filter.mp ha
    exact ⟨(mem_distinct _).mp hx, hm⟩)
  have hinv := linear_inventory S m xs
  change (entryLinears m ops).length ≤ unchargedLinears S m ops + ys.length at hinv
  omega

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

/-- The interval pays only for the part of its linear dimension unavailable from cheap
    operands and from the linear components of entering quadratic operands. -/
noncomputable def demand (S : Nat) (p : Program) (m : Mem) (ops suffix : List Inst) : Nat :=
  shapeFloor (targets p ops suffix) (entryQuads m ops).length - unchargedLinears S m ops

theorem interval_demand_le {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    demand S p m ops suffix ≤ traceCount isQZero S m ops := by
  have hnd : NoDup (targets p ops suffix) := noDup_filter _ (noDup_filter _ (noDup_finList 16))
  have hspan := interval_span ops suffix hr ht hd hc
  have hfloor := shape_floor_le
    (loomis_whitney_target_quotient _ _ _ hnd hspan : Rectangle _ _ _)
  have hcharge := entry_linear_charge S ops hr
  unfold demand
  omega

/-- For any two distinct permanent-write ordinals, the three interval demands
    add. Each expensive quadratic-free operand port is in just one interval. -/
theorem permanent_pair_demand (p : Program) (hv : ValidMatmul4x4 p)
    (S a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    let init := List.zip p.inputs (symbolicInputs 4)
    ∃ pre mid tail m n c d,
      p.ops = pre ++ mid ++ tail ∧
      (unwrittenOutIdxs p.outputs (mid ++ tail)).length = a ∧
      (unwrittenOutIdxs p.outputs tail).length = b ∧
      runOps init 0 pre = some (m,c) ∧ runOps m c mid = some (n,d) ∧
      demand S p init pre (mid ++ tail) + demand S p m mid tail + demand S p n tail [] ≤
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
  have hsum₁ := traceCount_append isQZero S pre (mid ++ tail) hpre hrest
  have hsum₂ := traceCount_append isQZero S mid tail hmid htail
  have hneed₁ := interval_demand_le S pre (mid ++ tail) hpre hrest hinit hc
  have hneed₂ := interval_demand_le S mid tail hmid htail hd₁ hc
  have hneed₃ := interval_demand_le S tail [] htail (by simp [runOps]) hd₂ hc
  refine ⟨pre,mid,tail,m,n,c,d,he,h₁,h₂,hpre,hmid,?_⟩
  rw [he,List.append_assoc,hsum₁,hsum₂]
  omega

end Matmul4x4.Proofs.TypedFinalCuts
