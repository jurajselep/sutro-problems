import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.TaggedCut

open Classical Spec Algebra Pigeonhole TierDecomp CutwidthM1 DependencyPaths LoomisWhitney SpaceTime FourUse

/-- Route a quadratic component through a suffix. The supplied function
    provides the fresh contribution of each multiplication. -/
def route (mul a : Nat → QuadForm) : List Inst → (Nat → QuadForm)
  | [] => a
  | .mul d _ _ :: rest =>
      route (fun j => mul (j + 1)) (fun b => if b = d then mul 0 else a b) rest
  | .add d s t :: rest =>
      route (fun j => mul (j + 1)) (fun b => if b = d then qAdd (a s) (a t) else a b) rest
  | .sub d s t :: rest =>
      route (fun j => mul (j + 1)) (fun b => if b = d then qAdd (a s) (a t) else a b) rest
  | .copy d s :: rest =>
      route (fun j => mul (j + 1)) (fun b => if b = d then a s else a b) rest

private theorem qAdd_shuffle (a b c d : QuadForm) :
    qAdd (qAdd a b) (qAdd c d) = qAdd (qAdd a c) (qAdd b d) := by
  funext i j
  simp only [qAdd]
  cases a i j <;> cases b i j <;> cases c i j <;> cases d i j <;> rfl

theorem route_add (post : List Inst) (mul other a b : Nat → QuadForm) :
    route (fun j => qAdd (mul j) (other j)) (fun d => qAdd (a d) (b d)) post =
      fun d => qAdd (route mul a post d) (route other b post d) := by
  induction post generalizing mul other a b with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp only [route] <;>
      rw [← ih] <;> congr 1 <;> funext d <;>
      split <;> first | rfl | apply qAdd_shuffle

/-- Alternating quadratic component at an address, with zero for an absent cell. -/
def quadAt (m : Mem) (d : Nat) : QuadForm :=
  qOfPoly ((memGet m d).getD [])

/-- The physical contribution of the cut values. Its complement in the
    outputs is the suffix's fresh products with their actual output tags. -/
def residual (m : Mem) (post : List Inst) : Nat → QuadForm :=
  route (fun _ => qZero) (quadAt m) post

/-- Suffix routing with the initial quadratic state erased. -/
def fresh (mul : Nat → QuadForm) (post : List Inst) : Nat → QuadForm :=
  route mul (fun _ => qZero) post

theorem route_split (post : List Inst) (m : Mem) (mul : Nat → QuadForm) :
    route mul (quadAt m) post =
      fun d => qAdd (residual m post d) (fresh mul post d) := by
  rw [residual, fresh, ← route_add]
  congr 1
  · funext j
    exact (quadXorMod.zero_add _).symm
  · funext d
    exact (quadXorMod.add_zero _).symm

/-- Collect the multiplication contributions of an actual read-before-write
    execution. Other positions have no injected contribution. -/
def injections (m : Mem) : List Inst → Nat → QuadForm
  | [] => fun _ => qZero
  | i :: rest => fun j =>
    match stepInst m 0 i with
    | none => qZero
    | some (next, _) =>
      match j with
      | 0 => if isMulInst i then quadAt next (instDst i) else qZero
      | j + 1 => injections next rest j

theorem route_actual (post : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf)) :
    route (injections m post) (quadAt m) post = quadAt f := by
  induction post generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    rfl
  | cons i rest ih =>
    simp only [runOps] at hr
    cases h : stepInst m c i with
    | none => simp [h] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [h] at hr
      have h0 : ∃ cn0, stepInst m 0 i = some (next, cn0) := by
        have := stepInst_zero_of_some h
        exact this
      obtain ⟨cn0, h0⟩ := h0
      have hold d (hne : d ≠ instDst i) : quadAt m d = quadAt next d := by
        unfold quadAt
        rw [stepInst_other_eq h hne]
      rw [← ih hr]
      cases i with
      | copy d s =>
        obtain ⟨v, hv, hs⟩ := stepInst_copy_inv h
        simp only [route, injections, h0]
        congr 1
        funext a
        split
        · rename_i e; subst a
          simp [quadAt, hv, hs, memGet_memSet_eq]
        · exact hold a ‹_›
      | add d s t =>
        obtain ⟨u, v, hu, hv, hs⟩ := stepInst_add_inv h
        simp only [route, injections, h0]
        congr 1
        funext a
        split
        · rename_i e; subst a
          simp [quadAt, hu, hv, hs, memGet_memSet_eq, qOfPoly_polyAdd]
        · exact hold a ‹_›
      | sub d s t =>
        obtain ⟨u, v, hu, hv, hs⟩ := stepInst_sub_inv h
        simp only [route, injections, h0]
        congr 1
        funext a
        split
        · rename_i e; subst a
          simp [quadAt, hu, hv, hs, memGet_memSet_eq, qOfPoly_polySub]
        · exact hold a ‹_›
      | mul d s t =>
        simp only [route, injections, h0, isMulInst, instDst, ite_true]
        congr 1
        funext a
        split
        · rename_i e; subst a
          rfl
        · exact hold a ‹_›

theorem actual_output_split (post : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf)) (d : Nat) :
    quadAt f d = qAdd (residual m post d) (fresh (injections m post) post d) := by
  have he := (route_actual post hr).symm.trans (route_split post m (injections m post))
  exact congrFun he d

private theorem route_vanishes (post : List Inst) (mul a : Nat → QuadForm)
    (test : QuadForm → Nat → Bool)
    (ha : ∀ q r, test (qAdd q r) = portSpace.add (test q) (test r))
    (hmul : ∀ j, test (mul j) = portSpace.zero)
    (hinit : ∀ d, test (a d) = portSpace.zero) :
    ∀ d, test (route mul a post d) = portSpace.zero := by
  induction post generalizing mul a with
  | nil => exact hinit
  | cons i rest ih =>
    cases i <;> simp only [route] <;>
      apply ih _ _ (fun j => hmul (j + 1)) <;> intro d <;> split
    all_goals first | exact hinit _ | exact hmul _ |
      rw [ha, hinit, hinit, portSpace.add_zero]

/-- A test that annihilates every suffix product sees the same target in
    the ordinary quotient and in the exact residual. The residual may also
    be tested by functionals that do not annihilate the individual products. -/
theorem ordinary_quotient_agrees (post : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (test : QuadForm → Nat → Bool) (hz : test qZero = portSpace.zero)
    (ha : ∀ q r, test (qAdd q r) = portSpace.add (test q) (test r))
    (hk : ∀ j, test (injections m post j) = portSpace.zero) (d : Nat) :
    test (quadAt f d) = test (residual m post d) := by
  rw [actual_output_split post hr d, ha]
  have hf := route_vanishes post (injections m post) (fun _ => qZero) test ha hk
    (fun _ => hz) d
  rw [show test (fresh (injections m post) post d) = portSpace.zero from hf,
    portSpace.add_zero]

/-- Quadratic cut dependencies, with multiplication's linear inputs omitted. -/
def carries : List Inst → List Nat → List Nat
  | [], outs => outs
  | i :: rest, outs =>
    let live := carries rest outs
    if instDst i ∈ live then
      (if isMulInst i then [] else instSrcs i) ++
        live.filter (fun a => a != instDst i)
    else live

private theorem carry_stays {i : Inst} {rest : List Inst} {outs : List Nat} {d : Nat}
    (h : d ∈ carries rest outs) (hne : d ≠ instDst i) :
    d ∈ carries (i :: rest) outs := by
  simp only [carries]
  split
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [hne]⟩)
  · exact h

private theorem carry_read {i : Inst} {rest : List Inst} {outs : List Nat} {d : Nat}
    (h : instDst i ∈ carries rest outs) (hn : isMulInst i = false)
    (hs : d ∈ instSrcs i) : d ∈ carries (i :: rest) outs := by
  simp [carries, h, hn, hs]

private theorem carry_step {i : Inst} {rest : List Inst} {outs : List Nat} {d : Nat}
    (h : d ∈ carries (i :: rest) outs) :
    d ∈ instSrcs i ∨ (d ∈ carries rest outs ∧ d ≠ instDst i) := by
  simp only [carries] at h
  split at h
  · rcases List.mem_append.mp h with hs | ht
    · by_cases hm : isMulInst i = true
      · simp [hm] at hs
      · exact Or.inl (by simpa [show isMulInst i = false by simpa using hm] using hs)
    · obtain ⟨hm, hne⟩ := List.mem_filter.mp ht
      exact Or.inr ⟨hm, by simpa using hne⟩
  · rename_i hd
    exact Or.inr ⟨h, fun eq => hd (eq ▸ h)⟩

private noncomputable def paidQuad (S : Nat) (m : Mem) (d : Nat) : Bool :=
  match memGet m d with
  | some v => decide (S < d ∧ isQNonZero v)
  | none => false

private theorem paid_length (S : Nat) (m : Mem) (srcs : List Nat) :
    (srcs.filter (paidQuad S m)).length = readPredCount isQNonZero S m srcs := by
  induction srcs with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.filter_cons, readPredCount, sumList_cons] at ih ⊢
    cases hm : memGet m d with
    | none => simpa [paidQuad, hm] using ih
    | some v =>
      simp only [paidQuad, hm]
      cases decide (S < d ∧ isQNonZero v) <;> simp [b2n, ih, Nat.add_comm]

private theorem carry_paid_len (post : List Inst) (outs : List Nat) (S : Nat)
    (m : Mem) (ports : List Nat) (hn : NoDup ports)
    (hp : ∀ d ∈ ports, d ∈ carries post outs ∧
      (d ∉ outs ∨ d ∈ post.map instDst) ∧ paidQuad S m d = true)
    {f : Mem} {c cf : Nat} (hr : runOps m c post = some (f, cf)) :
    ports.length ≤ traceCount isQNonZero S m post := by
  induction post generalizing m ports c with
  | nil =>
    cases ports with
    | nil => simp [traceCount]
    | cons d rest =>
      obtain ⟨hd, h, _⟩ := hp d (List.Mem.head _)
      exact False.elim (h.elim (fun nh => nh hd) (by simp))
  | cons i rest ih =>
    simp only [runOps] at hr
    cases h : stepInst m c i with
    | none => simp [h] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [h] at hr
      obtain ⟨cn0, h0⟩ := stepInst_zero_of_some h
      let hit := ports.filter (fun d => decide (d ∈ instSrcs i))
      let keep := ports.filter (fun d => decide (d ∉ instSrcs i))
      have hpart : hit.length + keep.length = ports.length :=
        (filter_partition_length (fun d => decide (d ∈ instSrcs i))
          (fun d => decide (d ∉ instSrcs i)) ports (by intro d _; simp)).symm
      have hhit : hit.length ≤ readPredCount isQNonZero S m (instSrcs i) := by
        rw [← paid_length]
        apply noDup_sublist_le 0 (noDup_filter _ hn)
        intro d hd
        obtain ⟨hp', hs⟩ := List.mem_filter.mp hd
        exact List.mem_filter.mpr ⟨of_decide_eq_true hs, (hp d hp').2.2⟩
      have hkeep : keep.length ≤ traceCount isQNonZero S next rest := by
        apply ih next keep (noDup_filter _ hn) _ hr
        intro d hd
        obtain ⟨hp', hsrc⟩ := List.mem_filter.mp hd
        obtain ⟨hd, hout, hpaid⟩ := hp d hp'
        obtain ⟨hrest, hne⟩ := (carry_step hd).resolve_left (of_decide_eq_true hsrc)
        have hout' : d ∉ outs ∨ d ∈ rest.map instDst := by
          rcases hout with hno | hw
          · exact Or.inl hno
          · exact Or.inr ((List.mem_cons.mp hw).resolve_left hne)
        exact ⟨hrest, hout', by simpa only [paidQuad, stepInst_other_eq h hne] using hpaid⟩
      simp only [traceCount, h0]
      omega

private theorem route_span (post : List Inst) (outs : List Nat) (a : Nat → QuadForm)
    (gs : List (Nat → Bool)) (test : QuadForm → Nat → Bool)
    (hz : test qZero = portSpace.zero)
    (ha : ∀ q r, test (qAdd q r) = portSpace.add (test q) (test r))
    (hstart : ∀ d ∈ carries post outs, InSpan portSpace gs (test (a d))) :
    ∀ d ∈ outs, InSpan portSpace gs (test (route (fun _ => qZero) a post d)) := by
  induction post generalizing a with
  | nil => exact hstart
  | cons i rest ih =>
    have hold d (hm : d ∈ carries rest outs) (hne : d ≠ instDst i) :=
      hstart d (carry_stays hm hne)
    have hread d (hm : instDst i ∈ carries rest outs) (hn : isMulInst i = false)
        (hs : d ∈ instSrcs i) := hstart d (carry_read hm hn hs)
    cases i <;> simp only [route] <;>
      apply ih <;> intro d hm <;> split
    · rename_i dest s h
      subst d
      exact hread s hm rfl (by simp [instSrcs])
    · exact hold d hm ‹_›
    · rename_i dest s t h
      subst d
      rw [ha]
      exact inSpan_add portSpace gs (hread s hm rfl (by simp [instSrcs]))
        (hread t hm rfl (by simp [instSrcs]))
    · exact hold d hm ‹_›
    · rename_i dest s t h
      subst d
      rw [ha]
      exact inSpan_add portSpace gs (hread s hm rfl (by simp [instSrcs]))
        (hread t hm rfl (by simp [instSrcs]))
    · exact hold d hm ‹_›
    · rw [hz]; exact inSpan_zero portSpace gs
    · exact hold d hm ‹_›

/-- Independent residuals modulo the cheap cut values and stable exits
    each require a distinct expensive suffix instruction read. -/
theorem residual_reads (m : Mem) (post : List Inst) (outs : List Nat) (S : Nat)
    {f : Mem} {c cf : Nat} (hr : runOps m c post = some (f, cf))
    (test : QuadForm → Nat → Bool) (hz : test qZero = portSpace.zero)
    (ha : ∀ q r, test (qAdd q r) = portSpace.add (test q) (test r))
    (hfree : ∀ d ∈ carries post outs,
      (d ≤ S ∨ (d ∈ outs ∧ d ∉ post.map instDst)) → test (quadAt m d) = portSpace.zero)
    (ws : List (Nat → Bool))
    (hpiv : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hw : ∀ w ∈ ws,
      InSpan portSpace (outs.map (fun d => test (residual m post d))) w) :
    ws.length ≤ traceCount isQNonZero S m post := by
  classical
  let paid := (dedupNat (carries post outs)).filter
    (fun d => paidQuad S m d && decide (d ∉ outs ∨ d ∈ post.map instDst))
  let gs := paid.map (fun d => test (quadAt m d))
  have hs : ∀ d ∈ carries post outs, InSpan portSpace gs (test (quadAt m d)) := by
    intro d hd
    by_cases hf : d ≤ S ∨ (d ∈ outs ∧ d ∉ post.map instDst)
    · rw [hfree d hd hf]
      exact inSpan_zero portSpace gs
    have hS : S < d := by
      have := mt Or.inl hf
      omega
    have ho : d ∉ outs ∨ d ∈ post.map instDst := by
      by_cases hout : d ∈ outs
      · exact Or.inr (Classical.byContradiction fun h => hf (Or.inr ⟨hout, h⟩))
      · exact Or.inl hout
    by_cases hq : quadAt m d = qZero
    · rw [hq, hz]
      exact inSpan_zero portSpace gs
    have hpaid : paidQuad S m d = true := by
      cases hm : memGet m d with
      | none => exact False.elim (hq (by simp only [quadAt, hm, Option.getD_none]; funext i j; simp [qOfPoly, qZero]))
      | some v => simpa [paidQuad, quadAt, hm, hS, isQNonZero] using hq
    exact inSpan_mem portSpace gs (List.mem_map.mpr
      ⟨d, List.mem_filter.mpr ⟨(mem_dedupNat _).mpr hd, Bool.and_eq_true_iff.mpr ⟨hpaid, decide_eq_true ho⟩⟩, rfl⟩)
  have hm := route_span post outs (quadAt m) gs test hz ha hs
  have hdim := pivots_le_length portSpace gs ws (fun j w => w j)
    (fun _ => rfl) (fun _ _ _ => rfl) hpiv (by
      intro w h
      apply inSpan_mono portSpace _ _ (hw w h)
      intro v hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
      exact hm d hd)
  have hc := carry_paid_len post outs S m paid (noDup_filter _ (noDup_dedupNat _)) (by
    intro d hd
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hd
    obtain ⟨hq, ho⟩ := Bool.and_eq_true_iff.mp ht
    exact ⟨(mem_dedupNat _).mp hm, of_decide_eq_true ho, hq⟩) hr
  simp only [gs, List.length_map] at hdim
  exact Nat.le_trans hdim hc

end Matmul4x4.Proofs.TaggedCut
