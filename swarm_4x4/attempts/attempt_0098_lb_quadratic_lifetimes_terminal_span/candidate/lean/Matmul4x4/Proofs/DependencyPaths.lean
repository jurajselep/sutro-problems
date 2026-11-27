import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.DependencyPaths

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical

private def operandList (products : List (LinVec × LinVec)) : List LinVec :=
  products.flatMap fun (u, v) => [u, v]

private theorem operandList_length (products : List (LinVec × LinVec)) :
    (operandList products).length = 2 * products.length := by
  induction products with
  | nil => rfl
  | cons uv rest ih =>
    simp [operandList, List.length_flatMap] at ih ⊢
    omega

private theorem wedge_image (products : List (LinVec × LinVec)) {u v : LinVec}
    (h : (u, v) ∈ products) : ImInSpan (operandList products) (wedge u v) := by
  intro j
  rw [iota_wedge]
  have hu : u ∈ operandList products := List.mem_flatMap.mpr ⟨(u,v), h, by simp⟩
  have hv : v ∈ operandList products := List.mem_flatMap.mpr ⟨(u,v), h, by simp⟩
  exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ hv))
    (inSpan_vScale _ _ (inSpan_mem linXorMod _ hu))

private theorem span_mixed (carries : List QuadForm) (products : List (LinVec × LinVec))
    {q : QuadForm}
    (h : InSpan quadXorMod (carries ++ products.map (fun w => wedge w.1 w.2)) q) :
    ∃ r, InSpan quadXorMod carries r ∧ ImInSpan (operandList products) (qAdd q r) := by
  have go : ∀ (generators : List QuadForm),
      (∀ g ∈ generators,
        ∃ r, InSpan quadXorMod carries r ∧ ImInSpan (operandList products) (qAdd g r)) →
      ∀ mask, ∃ r, InSpan quadXorMod carries r ∧
        ImInSpan (operandList products) (qAdd (comb quadXorMod generators mask) r) := by
    intro generators
    induction generators with
    | nil =>
      intro _ _
      refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
      change ImInSpan _ (quadXorMod.add quadXorMod.zero quadXorMod.zero)
      rw [quadXorMod.add_zero]
      intro j
      exact inSpan_zero linXorMod _
    | cons g tail ih =>
      intro hall mask
      obtain ⟨r, hr, hir⟩ := ih (fun x hx => hall x (List.Mem.tail _ hx)) (mask / 2)
      simp only [comb]
      split
      · obtain ⟨s, hs, his⟩ := hall g (List.Mem.head _)
        refine ⟨qAdd s r, inSpan_add quadXorMod _ hs hr, ?_⟩
        have he : qAdd (qAdd g (comb quadXorMod tail (mask / 2))) (qAdd s r) =
            qAdd (qAdd g s) (qAdd (comb quadXorMod tail (mask / 2)) r) := by
          funext i j
          simp only [qAdd]
          cases g i j <;> cases s i j <;> cases r i j <;>
            cases comb quadXorMod tail (mask / 2) i j <;> rfl
        rw [show quadXorMod.add = qAdd from rfl, he]
        exact imInSpan_qAdd his hir
      · exact ⟨r, hr, hir⟩
  obtain ⟨mask, _, rfl⟩ := h
  apply go
  intro g hg
  rcases List.mem_append.mp hg with hc | hp
  · refine ⟨g, inSpan_mem quadXorMod _ hc, ?_⟩
    change ImInSpan _ (quadXorMod.add g g)
    rw [quadXorMod.add_self]
    intro j
    exact inSpan_zero linXorMod _
  · obtain ⟨⟨u,v⟩, huv, rfl⟩ := List.mem_map.mp hp
    refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
    change ImInSpan _ (quadXorMod.add (wedge u v) quadXorMod.zero)
    rw [quadXorMod.add_zero]
    exact wedge_image products huv

/-- Any set of requested outputs supported by the suffix needs enough cut values
    to account for its dimension modulo the span of suffix operands. -/
theorem suffix_cut_bound (p : Program) (post : List Inst)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (outs : List (Fin 16)) (hn : NoDup outs) (carries : List QuadForm)
    (hl : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      InSpan quadXorMod carries (qOfPoly v)) :
    minDimLW (outs.length - carries.length) ≤
      2 * (collectEssMulWedgesExact m post p.outputs).length := by
  let products := collectEssMulWedgesExact m post p.outputs
  rw [← operandList_length products]
  apply loomis_whitney_minDim outs carries _ hn
  intro idx _
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  have hi : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
  have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
    have he : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
    conv => lhs; rw [he]
    exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
  apply span_mixed
  rw [← hq]
  exact essMulWedgesExact_span_from_quads post m f c cf p.outputs carries hr hd hl
    _ (nthDef_mem 0 p.outputs _ hi) _ (hout _ hi)

-- Suffix read injection adapted from attempt 77.
private theorem live_source_or_stays {m next : Mem} {i : Inst} {out : List Nat} {a : Nat}
    (ha : a ∈ stepQLiveExact m next i out) :
    a ∈ instSrcs i ∨ (a ∈ out ∧ a ≠ instDst i) := by
  have stays {d : Nat} (h : a ∈ out.filter (fun x => decide (x ≠ d))) :
      a ∈ out ∧ a ≠ d :=
    let ⟨hout, hne⟩ := List.mem_filter.mp h
    ⟨hout, of_decide_eq_true hne⟩
  cases i <;> simp only [stepQLiveExact, instDst] at ha ⊢
  case mul => exact Or.inr (stays ha)
  all_goals
    split at ha
    · split at ha
      · split at ha
        · exact Or.inr (stays ha)
        · rcases List.mem_append.mp ha with h | h
          · exact Or.inl (List.mem_filter.mp h).1
          · exact Or.inr (stays h)
      · exact Or.inr (stays ha)
    · rename_i hn
      exact Or.inr ⟨ha, fun he => hn (decide_eq_true (he ▸ ha))⟩

private noncomputable def paid (S : Nat) (m : Mem) (a : Nat) : Bool :=
  match memGet m a with
  | some v => decide (a > S ∧ isQNonZero v)
  | none => false

private theorem paid_length (S : Nat) (m : Mem) (srcs : List Nat) :
    (srcs.filter (paid S m)).length = readPredCount isQNonZero S m srcs := by
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, readPredCount, sumList_cons] at ih ⊢
    cases hm : memGet m a with
    | none => simpa [paid, hm] using ih
    | some v =>
      simp only [paid, hm]
      cases decide (a > S ∧ isQNonZero v) <;> simp [b2n, ih, Nat.add_comm]

/-- The live quadratic versions above the threshold at a cut. -/
private noncomputable def expensiveLive (S : Nat) (m : Mem) (live : List Nat) :=
  (dedupNat live).filter (paid S m)

/-- Count each live expensive multiplication birth separately, including
    recomputations at the same address. -/
noncomputable def expensiveBirths (S : Nat) (m : Mem) (ops : List Inst) (outs : List Nat) : Nat :=
  match ops with
  | [] => 0
  | i :: tail =>
    match stepInst m 0 i with
    | none => 0
    | some (next, _) =>
      b2n (isMulInst i && paid S next (instDst i) &&
        decide (instDst i ∈ qLiveExactBefore next tail outs)) +
        expensiveBirths S next tail outs

private theorem stay_paid {S : Nat} {m next : Mem} {c c' : Nat} {i : Inst} {a : Nat}
    (hs : stepInst m c i = some (next, c')) (hne : a ≠ instDst i) :
    paid S next a = paid S m a := by
  simp only [paid, stepInst_other_eq hs hne]

private theorem charge_step (S : Nat) {m next : Mem} {c c' : Nat} {i : Inst}
    (hs : stepInst m c i = some (next, c')) (live : List Nat) :
    (expensiveLive S m (stepQLiveExact m next i live)).length +
      b2n (isMulInst i && paid S next (instDst i) && decide (instDst i ∈ live)) ≤
    (expensiveLive S next live).length + readPredCount isQNonZero S m (instSrcs i) := by
  let before := expensiveLive S m (stepQLiveExact m next i live)
  let after := expensiveLive S next live
  let hit := before.filter fun a => decide (a ∈ instSrcs i)
  let keep := before.filter fun a => decide (a ∉ instSrcs i)
  change before.length + _ ≤ after.length + _
  have hnd : NoDup before := noDup_filter _ (noDup_dedupNat _)
  have hpart : hit.length + keep.length = before.length :=
    (filter_partition_length (fun a => decide (a ∈ instSrcs i))
      (fun a => decide (a ∉ instSrcs i)) before (by intro a _; simp)).symm
  have hhit : hit.length ≤ readPredCount isQNonZero S m (instSrcs i) := by
    rw [← paid_length]
    apply noDup_sublist_le 0 (noDup_filter _ hnd)
    intro a ha
    obtain ⟨hb, hsrc⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨of_decide_eq_true hsrc, (List.mem_filter.mp hb).2⟩
  have hkeep : ∀ a ∈ keep, a ∈ after ∧ a ≠ instDst i := by
    intro a ha
    obtain ⟨hb, hnread⟩ := List.mem_filter.mp ha
    obtain ⟨hl, hpaid⟩ := List.mem_filter.mp hb
    rcases live_source_or_stays ((mem_dedupNat _).mp hl) with hsrc | ⟨ha', hne⟩
    · exact False.elim (of_decide_eq_true hnread hsrc)
    · exact ⟨List.mem_filter.mpr ⟨(mem_dedupNat _).mpr ha', by rwa [stay_paid hs hne]⟩, hne⟩
  by_cases hborn : (isMulInst i && paid S next (instDst i) && decide (instDst i ∈ live)) = true
  · rw [hborn]; change before.length + 1 ≤ after.length + _
    have htest := Bool.and_eq_true_iff.mp hborn
    have hd : instDst i ∈ after := List.mem_filter.mpr
      ⟨(mem_dedupNat _).mpr (of_decide_eq_true htest.2), (Bool.and_eq_true_iff.mp htest.1).2⟩
    have hn : NoDup (instDst i :: keep) :=
      ⟨fun h => (hkeep _ h).2 rfl, noDup_filter _ hnd⟩
    have hle := noDup_sublist_le 0 hn (ys := after) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hd
      · exact (hkeep a ha).1)
    simp only [List.length_cons] at hle
    omega
  · rw [Bool.eq_false_iff.mpr hborn]; change before.length + 0 ≤ after.length + _
    have hle : keep.length ≤ after.length := noDup_sublist_le 0 (noDup_filter _ hnd : NoDup keep)
      (ys := after) (fun a ha => (hkeep a ha).1)
    omega

/-- Expensive crossing versions and new expensive product versions compete
    for the same suffix read budget. Exit reads are charged once at the end. -/
theorem crossing_and_births (S : Nat) (post : List Inst) (p : Program)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f, cf)) :
    (expensiveLive S m (qLiveExactBefore m post p.outputs)).length +
        expensiveBirths S m post p.outputs ≤
      (expensiveLive S f p.outputs).length + traceCount isQNonZero S m post := by
  induction post generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    simp [qLiveExactBefore, expensiveBirths, traceCount]
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hs' := charge_step S hs (qLiveExactBefore next tail p.outputs)
      have ht := ih hr
      simp only [qLiveExactBefore, expensiveBirths, traceCount, hs0]
      omega

/-- For the last three essential multiplications the output span still needs
    sixteen prefix quadratic generators. Any cheap generator can be supplied
    by a live cheap cell. Expensive generators share the read budget with
    expensive births, with one allowance per expensive exit. -/
theorem late_dependency_cut (p : Program) (post : List Inst) (S : Nat)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (cheap : List QuadForm)
    (hcheap : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      a ≤ S → InSpan quadXorMod cheap (qOfPoly v))
    (hthree : (collectEssMulWedgesExact m post p.outputs).length ≤ 3) :
    16 + expensiveBirths S m post p.outputs ≤
      cheap.length + exitReadsAbove S p + traceCount isQNonZero S m post := by
  let high := expensiveLive S m (qLiveExactBefore m post p.outputs)
  let forms := high.map fun a => qOfPoly ((memGet m a).getD [])
  have hcover (a : Nat) (ha : a ∈ qLiveExactBefore m post p.outputs)
      (v : Poly) (hv : memGet m a = some v) :
      InSpan quadXorMod (cheap ++ forms) (qOfPoly v) := by
    by_cases hs : a ≤ S
    · exact inSpan_mono quadXorMod _
        (fun q hq => inSpan_mem quadXorMod _ (List.mem_append_left _ hq)) (hcheap a ha v hv hs)
    by_cases hz : qOfPoly v = qZero
    · rw [hz]; exact inSpan_zero quadXorMod _
    have hh : a ∈ high := List.mem_filter.mpr
      ⟨(mem_dedupNat _).mpr ha, by simp [paid, hv, show S < a by omega, show isQNonZero v from hz]⟩
    exact inSpan_mem quadXorMod _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a, hh, by simp [hv]⟩))
  have hmin := suffix_cut_bound p post hr hc hd (finList 16) (noDup_finList 16)
    (cheap ++ forms) hcover
  simp only [length_finList, List.length_append, forms, List.length_map] at hmin
  have h16 : 16 ≤ cheap.length + high.length := by
    unfold minDimLW at hmin
    simp only [beq_iff_eq] at hmin
    repeat first | omega | split at hmin
  have hcount := crossing_and_births S post p hr
  have hf : (expensiveLive S f p.outputs).length ≤ exitReadsAbove S p := by
    have he : countGt S p.outputs = (p.outputs.filter fun a => decide (S < a)).length := by
      generalize p.outputs = out
      induction out with
      | nil => rfl
      | cons a xs ih =>
        by_cases ha : S < a <;> simp [countGt, sumList_cons, ha] at ih ⊢ <;> omega
    unfold exitReadsAbove
    rw [he]
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    obtain ⟨hal, hap⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨(mem_dedupNat _).mp hal, ?_⟩
    unfold paid at hap
    cases h : memGet f a <;> simp [h] at hap
    exact decide_eq_true hap.1
  change high.length + _ ≤ _ at hcount
  omega


open Matmul4x4.Proofs.CutwidthM1

def portSpace : XorMod (Nat → Bool) where
  zero := fun _ => false
  add x y := fun j => bxor (x j) (y j)
  add_zero x := by funext j; exact bxor_false _
  zero_add x := by funext j; exact false_bxor _
  add_comm x y := by funext j; exact bxor_comm _ _
  add_assoc x y z := by funext j; exact bxor_assoc _ _ _
  add_self x := by funext j; exact bxor_self _

/-- A forward certificate for a projected suffix. The multiplication clause
    is local to each actual read-before-write step. Its seeds can therefore
    include recomputed products. -/
def MulPorts (project : Poly → Nat → Bool) (seeds : List (Nat → Bool)) :=
  fun i (_m next : Mem) =>
    isMulInst i = true → ∀ v, memGet next (instDst i) = some v →
      InSpan portSpace seeds (project v)

private theorem step_project (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds gs : List (Nat → Bool)) (hseed : seeds ⊆ gs)
    {i : Inst} {m next : Mem} {c c' : Nat}
    (hs : stepInst m c i = some (next,c'))
    (hmul : MulPorts project seeds i m next)
    (hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v → InSpan portSpace gs (project v))
    {v : Poly} (hv : memGet next (instDst i) = some v) : InSpan portSpace gs (project v) := by
  cases i with
  | mul d s t =>
    exact inSpan_mono portSpace seeds (fun _ h => inSpan_mem portSpace gs (hseed h))
      (hmul rfl _ hv)
  | copy d s =>
    obtain ⟨w, hw, hm⟩ := stepInst_copy_inv hs
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hsrc s _ (by simp [instSrcs]) hw
  | add d s t =>
    obtain ⟨x, y, hx, hy, hm⟩ := stepInst_add_inv hs
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [hadd]
    exact inSpan_add portSpace gs (hsrc s _ (by simp [instSrcs]) hx)
      (hsrc t _ (by simp [instSrcs]) hy)
  | sub d s t =>
    obtain ⟨x, y, hx, hy, hm⟩ := stepInst_sub_inv hs
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [hsub]
    exact inSpan_add portSpace gs (hsrc s _ (by simp [instSrcs]) hx)
      (hsrc t _ (by simp [instSrcs]) hy)

/-- Every read operand and final output in the suffix has a joint linear and
    quadratic representation from the same cut cells and the product seeds. -/
theorem replay_ports (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds gs : List (Nat → Bool)) (hseed : seeds ⊆ gs)
    (post : List Inst) (outs : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂)
    (hstart : ∀ a ∈ liveAt post outs, ∀ v, memGet m a = some v → InSpan portSpace gs (project v)) :
    (∀ a ∈ outs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) ∧
    (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (project v)) := by
  induction post generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    refine ⟨fun a ha => hstart a (mem_liveAt_nil ha), ?_⟩
    intro pre i rest m₁ c₁ a v h
    cases pre <;> simp at h
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hs] at hr
      have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
          InSpan portSpace gs (project v) :=
        fun a v ha => hstart a (mem_liveAt_of_src tail outs ha) v
      obtain ⟨hb, hrds⟩ := ih hr (by
        intro pre j rest m₁ m₂ c₁ c₂ he hrun hstep
        exact hgate (i :: pre) j rest m₁ m₂ c₁ c₂ (by simp [he])
          (by simpa only [runOps, hs] using hrun) hstep) (by
        intro a ha v hv
        by_cases he : a = instDst i
        · subst a
          exact step_project project hadd hsub seeds gs hseed hs
            (hgate [] i tail m next c cn rfl rfl hs) hsrc hv
        · exact hstart a (mem_liveAt_of_ne_dst tail outs ha he) v
            (by rwa [stepInst_other_eq hs he] at hv))
      refine ⟨hb, ?_⟩
      intro pre j rest m₁ c₁ a v he hrun ha hv
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, _⟩ := hrun
        exact hsrc a v ha hv
      | cons k pre =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        exact hrds pre j rest m₁ c₁ a v he (by simpa only [runOps, hs] using hrun) ha hv

/-- A suffix with a certificate for n independent projected ports and at
    most k new seed vectors requires n-k live cells at the cut. -/
theorem certified_suffix_reads (p : Program) (post : List Inst) (S n : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂)
    (witnesses : List (Nat → Bool)) (hlen : witnesses.length = n)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero witnesses i j = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
       (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
       (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
       ∀ w ∈ witnesses, InSpan portSpace gs w) :
    n - (S + seeds.length) ≤ countGt S (allSrcs post) + exitReadsAbove S p := by
  let gs := (liveTau post p.outputs).map (fun a => project ((memGet m a).getD [])) ++ seeds
  obtain ⟨hfinal, hreads⟩ := replay_ports project hadd hsub seeds gs
    (fun _ h => List.mem_append_right _ h) post p.outputs hr hgate (by
      intro a ha v hv
      apply inSpan_mem portSpace gs
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr ha, by simp [hv]⟩)
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert gs hfinal hreads)
  have hcharge := suffix_exit_reads_ge S p post hr hout
  simp only [hlen, gs, List.length_append, List.length_map] at hdim
  omega


private def aCoord (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
private def bCoord (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem columnA_eval :
    ∀ i k j t : Fin 4, ∀ x : Fin 32,
      cOut i j (bCoord k t) x = (if j = t then unitVec (aCoord i k) x else false) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem columnB_eval :
    ∀ k j i t : Fin 4, ∀ x : Fin 32,
      cOut i j (aCoord t k) x = (if i = t then unitVec (bCoord k j) x else false) := by
  decide

/-- Every nonzero linear functional sees four independent output
    contractions, with a row or column chosen by one of its nonzero units. -/
theorem four_contracted_outputs (dual : LinVec → Bool) (hz : dual vZero = false)
    (hne : ∃ x : Fin 32, dual (unitVec x) = true) :
    ∃ (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32),
      ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t) := by
  obtain ⟨x, hx⟩ := hne
  by_cases hA : x.val < 16
  · let i : Fin 4 := ⟨x.val / 4, by omega⟩
    let k : Fin 4 := ⟨x.val % 4, by omega⟩
    have he : aCoord i k = x := by apply Fin.ext; simp [aCoord, i, k]; omega
    refine ⟨fun _ => i, id, bCoord k, ?_⟩
    intro j t
    by_cases h : j = t
    · have hvec : iota (cOut i j) (bCoord k t) = unitVec x := by
        funext r
        simpa [iota, h, he] using columnA_eval i k j t r
      simp only [id]; rw [hvec, hx]; simp [h]
    · have hvec : iota (cOut i j) (bCoord k t) = vZero := by
        funext r
        simpa [iota, h, vZero] using columnA_eval i k j t r
      simp [h, hvec, hz]
  · let k : Fin 4 := ⟨(x.val - 16) / 4, by omega⟩
    let j : Fin 4 := ⟨(x.val - 16) % 4, by omega⟩
    have he : bCoord k j = x := by apply Fin.ext; simp [bCoord, j, k]; omega
    refine ⟨id, fun _ => j, fun t => aCoord t k, ?_⟩
    intro i t
    by_cases h : i = t
    · have hvec : iota (cOut i j) (aCoord t k) = unitVec x := by
        funext r
        simpa [iota, h, he] using columnB_eval k j i t r
      simp only [id]; rw [hvec, hx]; simp [h]
    · have hvec : iota (cOut i j) (aCoord t k) = vZero := by
        funext r
        simpa [iota, h, vZero] using columnB_eval k j i t r
      simp [h, hvec, hz]

/-- Test the 32 linear coordinates and four selected contractions of each
    quadratic component. For mixed intermediates both tests use the same
    cell and hence the same coefficient in a span representation. -/
def rankLossProjection (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (v : Poly) (j : Nat) : Bool :=
  if h : j < 32 then lOfPoly v ⟨j,h⟩
  else if k : j - 32 < 4 then dual (iota (qOfPoly v) (coord ⟨j - 32,k⟩))
  else false

theorem rankLossProjection_add (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    rankLossProjection dual coord (polyAdd x y) =
      portSpace.add (rankLossProjection dual coord x) (rankLossProjection dual coord y) := by
  funext j
  change rankLossProjection dual coord (polyAdd x y) j =
    bxor (rankLossProjection dual coord x j) (rankLossProjection dual coord y j)
  unfold rankLossProjection
  split
  · simp [lOfPoly_polyAdd, vAdd]
  · split
    · rw [qOfPoly_polyAdd, ← hd]
      rfl
    · rfl

theorem rankLossProjection_sub (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    rankLossProjection dual coord (polySub x y) =
      portSpace.add (rankLossProjection dual coord x) (rankLossProjection dual coord y) := by
  funext j
  change rankLossProjection dual coord (polySub x y) j =
    bxor (rankLossProjection dual coord x j) (rankLossProjection dual coord y j)
  unfold rankLossProjection
  split
  · simp [lOfPoly_polySub, vAdd]
  · split
    · rw [qOfPoly_polySub, ← hd]
      rfl
    · rfl

end Matmul4x4.Proofs.DependencyPaths
