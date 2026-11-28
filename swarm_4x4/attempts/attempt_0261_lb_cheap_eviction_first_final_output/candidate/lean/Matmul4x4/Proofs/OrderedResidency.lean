import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.OrderedResidency

open Matmul4x4.Spec
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.FourUse

/-- The shared A row and two B columns for C[0,0] and C[0,1]. -/
def port (a : Fin 12) : Fin 32 :=
  ⟨if a.val < 4 then a.val else if a.val < 8 then 16 + 4 * (a.val - 4)
    else 17 + 4 * (a.val - 8), by
    split
    · omega
    · split <;> omega⟩

abbrev Linear := Fin 12 → Bool
abbrev Tag := Fin 12 → Fin 12 → Bool

def tag (q : QuadForm) : Tag := fun a b => q (port a) (port b)
def xorTag (x y : Tag) : Tag := fun a b => bxor (x a b) (y a b)
def xorLinear (x y : Linear) : Linear := fun a => bxor (x a) (y a)
def product (x y : Linear) : Tag := fun a b =>
  bxor (x a && y b) (x b && y a)

structure Value where
  quadratic : Bool
  linear : Linear
  alternating : Tag

noncomputable def observeValue (v : Poly) : Value :=
  ⟨@decide _ (Classical.propDecidable (isQNonZero v)), lOfPoly v ∘ port, tag (qOfPoly v)⟩

def expectedValue (j : Fin 16) : Value :=
  ⟨true, fun _ => false, tag (qOfPoly (nthDef [] (expectedMatmulOutputs 4) j.val))⟩

structure State where
  cells : Fin 36 → Option Value
  finalized : Fin 16 → Bool

def cellAddr {n : Nat} (j : Fin n) : Nat := j.val + 1

def outAddr (outs : List Nat) (j : Fin 16) : Nat := nthDef 0 outs j.val

/-- Physical cheap-cell subset occupied by permanent results at this boundary. -/
def occupied (outs : List Nat) (s : State) (cell : Fin 4) : Prop :=
  ∃ j, outAddr outs j = cellAddr cell ∧ s.finalized j = true

def WellFormed (v : Value) : Prop :=
  v.quadratic = false → v.alternating = tag qZero

def CanRead (outs : List Nat) (s : State) (a : Nat) (v : Value) : Prop :=
  WellFormed v ∧
  (∀ cell, cellAddr cell = a → s.cells cell = some v) ∧
  (∀ j, outAddr outs j = a → s.finalized j = true → v = expectedValue j)

abbrev Read := Nat × Value

def Operands : Inst → List Read → Value → Prop
  | .copy _ a, [(b, v)], result => a = b ∧ result = v
  | .add _ a b, [(x, u), (y, v)], result
  | .sub _ a b, [(x, u), (y, v)], result =>
      a = x ∧ b = y ∧ result.linear = xorLinear u.linear v.linear ∧
        result.alternating = xorTag u.alternating v.alternating ∧
        (result.quadratic = true → u.quadratic = true ∨ v.quadratic = true)
  | .mul _ a b, [(x, u), (y, v)], result =>
      a = x ∧ b = y ∧ result.linear = (fun _ => false) ∧
        result.alternating = product u.linear v.linear ∧
        (result.quadratic = true → u.quadratic = false ∧ v.quadratic = false ∧ a ≠ b)
  | _, _, _ => False

/-- Read from the old state, then evict at the destination and optionally lock it. -/
def Allowed (outs : List Nat) (s t : State) (i : Inst) (reads : List Read)
    (result : Value) (newFinal : Fin 16 → Bool) (essential : Bool) : Prop :=
  Operands i reads result ∧ WellFormed result ∧
  (essential = true → isMulInst i = true ∧ result.quadratic = true) ∧
  (∀ r ∈ reads, CanRead outs s r.1 r.2) ∧
  (∀ r ∈ reads, ∀ r' ∈ reads, r.1 = r'.1 → r.2 = r'.2) ∧
  (∀ j, outAddr outs j = instDst i → s.finalized j = false) ∧
  (∀ j, newFinal j = true → outAddr outs j = instDst i ∧ result = expectedValue j) ∧
  (∀ cell, t.cells cell =
    if cellAddr cell = instDst i then some result else s.cells cell) ∧
  (∀ j, t.finalized j = (s.finalized j || newFinal j))

def permanent (outs : List Nat) (tail : List Inst) (j : Fin 16) : Bool :=
  !(tail.map instDst).contains (outAddr outs j)

noncomputable def observe (outs : List Nat) (m : Mem) (tail : List Inst) : State :=
  ⟨fun cell => (memGet m (cellAddr cell)).map observeValue, permanent outs tail⟩

private theorem permanent_true {outs : List Nat} {tail : List Inst} {j : Fin 16} :
    permanent outs tail j = true ↔ outAddr outs j ∉ tail.map instDst := by
  simp [permanent]

private theorem final_lookup {outs : List Nat} {m f : Mem} {c cf fc : Nat} {tail : List Inst}
    (hr : runOps m c tail = some (f,cf))
    (hc : collectOutputs f cf outs = some (expectedMatmulOutputs 4, fc))
    {j : Fin 16} (hj : permanent outs tail j = true) :
    memGet m (outAddr outs j) = some (nthDef [] (expectedMatmulOutputs 4) j.val) := by
  obtain ⟨hlen, _, hlookup⟩ := collectOutputs_props outs hc
  rw [← runOps_not_dst_eq tail hr (permanent_true.mp hj)]
  exact hlookup j.val (by rw [hlen, expectedMatmulOutputs4_len]; exact j.isLt)

private theorem final_nonzero (j : Fin 16) :
    isQNonZero (nthDef [] (expectedMatmulOutputs 4) j.val) := by
  have he : j.val = 4 * (j.val / 4) + j.val % 4 := by omega
  have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j.val) = cOutIdx j := by
    conv => lhs; rw [he]
    exact qOfPoly_expected ⟨j.val / 4, by omega⟩ ⟨j.val % 4, by omega⟩
  unfold isQNonZero
  rw [hq]
  intro hz
  apply cOutIdx_not_imDimLe_7 j
  rw [hz]
  rw [← wedge_self vZero]
  exact imDimLe_mono (by decide) (imDimLe_wedge _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero :
    ∀ (j : Fin 16) (a : Fin 12),
      lOfPoly (nthDef [] (expectedMatmulOutputs 4) j.val) (port a) = false := by decide

private theorem expected_observed (j : Fin 16) :
    observeValue (nthDef [] (expectedMatmulOutputs 4) j.val) = expectedValue j := by
  unfold observeValue expectedValue
  rw [@decide_eq_true _ (Classical.propDecidable _) (final_nonzero j)]
  congr
  exact funext (expected_linear_zero j)

private theorem observeValue_quad_true {v : Poly} :
    (observeValue v).quadratic = true ↔ isQNonZero v := by
  simp [observeValue]

private theorem observeValue_quad_false {v : Poly} :
    (observeValue v).quadratic = false ↔ qOfPoly v = qZero := by
  change (@decide _ (Classical.propDecidable (isQNonZero v))) = false ↔ _
  by_cases h : qOfPoly v = qZero
  · rw [@decide_eq_false _ (Classical.propDecidable _) (fun hn => hn h)]
    simp [h]
  · rw [@decide_eq_true _ (Classical.propDecidable _) (show isQNonZero v from h)]
    simp [h]

private theorem observeValue_wellFormed (v : Poly) : WellFormed (observeValue v) :=
  fun h => congrArg tag (observeValue_quad_false.mp h)

private theorem read_observed {outs : List Nat} {m f : Mem} {c cf fc : Nat}
    {tail : List Inst} {a : Nat} {v : Poly}
    (hr : runOps m c tail = some (f,cf))
    (hc : collectOutputs f cf outs = some (expectedMatmulOutputs 4, fc))
    (hread : memGet m a = some v) :
    CanRead outs (observe outs m tail) a (observeValue v) := by
  refine ⟨observeValue_wellFormed v, ?_, ?_⟩
  · intro cell ha
    simp [observe, ha, hread]
  · intro j ha hj
    have hf := final_lookup hr hc hj
    rw [ha, hread, Option.some.injEq] at hf
    rw [hf, expected_observed]

private theorem xor_operands {u v w : Poly}
    (hl : lOfPoly w = vAdd (lOfPoly u) (lOfPoly v))
    (h : qOfPoly w = qAdd (qOfPoly u) (qOfPoly v)) :
    (observeValue w).linear = xorLinear (observeValue u).linear (observeValue v).linear ∧
    (observeValue w).alternating = xorTag (observeValue u).alternating (observeValue v).alternating ∧
      ((observeValue w).quadratic = true →
        (observeValue u).quadratic = true ∨ (observeValue v).quadratic = true) := by
  refine ⟨?_, ?_, ?_⟩
  · change lOfPoly w ∘ port = _
    rw [hl]
    rfl
  · change tag (qOfPoly w) = _
    rw [h]
    rfl
  · simp only [observeValue_quad_true, isQNonZero, h]
    by_cases hu : qOfPoly u = qZero
    · by_cases hv : qOfPoly v = qZero
      · rw [hu, hv]
        simp [show qAdd qZero qZero = qZero from rfl]
      · exact fun _ => Or.inr hv
    · exact fun _ => Or.inl hu

/-- The event labels record every source occurrence, including repeated operands. -/
theorem step_maps {outs : List Nat} {m n f : Mem} {c d cf fc : Nat}
    {i : Inst} {tail : List Inst}
    (liveAfter : List Nat)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c i = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf outs = some (expectedMatmulOutputs 4, fc)) :
    ∃ (reads : List Read) (result : Value) (newFinal : Fin 16 → Bool),
      Allowed outs (observe outs m (i :: tail)) (observe outs n tail) i reads result newFinal
        (decide (essMulDelta m n liveAfter i = 1)) ∧
      reads.map Prod.fst = instSrcs i ∧
      (∀ r ∈ reads, ∃ v, memGet m r.1 = some v ∧ observeValue v = r.2) := by
  have hrun : runOps m c (i :: tail) = some (f, cf) := by simp [runOps, hs, ht]
  have finish (reads : List Read) (v : Poly) (hn : n = memSet m (instDst i) v)
      (ho : Operands i reads (observeValue v))
      (he : essMulDelta m n liveAfter i = 1 → isMulInst i = true ∧ (observeValue v).quadratic = true)
      (hsrc : reads.map Prod.fst = instSrcs i)
      (hread : ∀ r ∈ reads, ∃ w, memGet m r.1 = some w ∧ observeValue w = r.2) :
      ∃ reads result newFinal,
        Allowed outs (observe outs m (i :: tail)) (observe outs n tail) i reads result newFinal
        (decide (essMulDelta m n liveAfter i = 1)) ∧
        reads.map Prod.fst = instSrcs i ∧
        (∀ r ∈ reads, ∃ w, memGet m r.1 = some w ∧ observeValue w = r.2) := by
    let fresh : Fin 16 → Bool := fun j => (outAddr outs j == instDst i) && permanent outs tail j
    refine ⟨reads, observeValue v, fresh, ⟨ho, observeValue_wellFormed v, fun h => he (of_decide_eq_true h), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsrc, hread⟩
    · intro r hr
      obtain ⟨w, hw, he⟩ := hread r hr
      rw [← he]
      exact read_observed hrun hc hw
    · intro r hr r' hr' h
      obtain ⟨w, hw, hval⟩ := hread r hr
      obtain ⟨w', hw', hval'⟩ := hread r' hr'
      rw [h, hw', Option.some.injEq] at hw
      rw [← hval, ← hval', hw]
    · intro j hj
      simp [observe, permanent, hj]
    · intro j hj
      obtain ⟨he, hp⟩ : outAddr outs j = instDst i ∧ permanent outs tail j = true := by
        simpa [fresh] using hj
      have hval := final_lookup ht hc hp
      rw [hn, he, memGet_memSet_eq, Option.some.injEq] at hval
      exact ⟨he, hval ▸ expected_observed j⟩
    · intro cell
      by_cases h : cellAddr cell = instDst i
      · simp [observe, hn, h, memGet_memSet_eq]
      · simp [observe, hn, h, memGet_memSet_ne _ _ h]
    · intro j
      by_cases h : outAddr outs j = instDst i
      · simp [observe, fresh, permanent, h]
      · simp [observe, fresh, permanent, h]
  cases i with
  | copy dst a =>
    obtain ⟨u, hu, hn⟩ := stepInst_copy_inv hs
    exact finish [(a, observeValue u)] u hn ⟨rfl, rfl⟩ (by simp [essMulDelta]) rfl (by
      intro r hr
      simp at hr
      subst r
      exact ⟨u, hu, rfl⟩)
  | add dst a b =>
    obtain ⟨u, v, hu, hv, hn⟩ := stepInst_add_inv hs
    exact finish [(a, observeValue u), (b, observeValue v)] (polyAdd u v) hn
      ⟨rfl, rfl, xor_operands (lOfPoly_polyAdd u v) (qOfPoly_polyAdd u v)⟩ (by simp [essMulDelta]) rfl (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨u, hu, rfl⟩
        · exact ⟨v, hv, rfl⟩)
  | sub dst a b =>
    obtain ⟨u, v, hu, hv, hn⟩ := stepInst_sub_inv hs
    exact finish [(a, observeValue u), (b, observeValue v)] (polySub u v) hn
      ⟨rfl, rfl, xor_operands (lOfPoly_polySub u v) (qOfPoly_polySub u v)⟩ (by simp [essMulDelta]) rfl (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨u, hu, rfl⟩
        · exact ⟨v, hv, rfl⟩)
  | mul dst a b =>
    obtain ⟨u, v, w, hu, hv, hp, hn⟩ := stepInst_mul_inv hs
    obtain ⟨_, hl, hw, hz⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hp
    refine finish [(a, observeValue u), (b, observeValue v)] w hn ⟨rfl, rfl, ?_, ?_, ?_⟩ ?_ rfl ?_
    · change lOfPoly w ∘ port = _
      rw [hl]
      rfl
    · change tag (qOfPoly w) = _
      rw [hw]
      rfl
    · intro h
      obtain ⟨hu0, hv0⟩ := hz (observeValue_quad_true.mp h)
      refine ⟨observeValue_quad_false.mpr hu0, observeValue_quad_false.mpr hv0, ?_⟩
      intro hab
      rw [hab, hv, Option.some.injEq] at hu
      exact observeValue_quad_true.mp h (by rw [hw, hu, wedge_self])
    · intro h
      refine ⟨rfl, observeValue_quad_true.mpr ?_⟩
      simp only [essMulDelta, hu, hv, hn, memGet_memSet_eq] at h
      split at h
      · rename_i hyes
        exact (@of_decide_eq_true (dst ∈ liveAfter ∧ qOfPoly w ≠ qZero)
          (@instDecidableAnd _ _ (inferInstance) (@instDecidableNot _ (Classical.propDecidable _))) hyes).2
      · contradiction
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩

def readCost (reads : List Read) : Nat := sumList (addrCost ∘ Prod.fst) reads

private theorem readCost_of_sources {i : Inst} {reads : List Read}
    (h : reads.map Prod.fst = instSrcs i) : readCost reads = instReadCost i := by
  rw [instReadCost_eq_sumList, ← h]
  clear h
  induction reads with
  | nil => rfl
  | cons r tail ih =>
    simp only [readCost, List.map_cons, sumList_cons, Function.comp_apply] at ih ⊢
    rw [ih]

/-- The edge charge sums the actual read occurrences in order. -/
inductive Path (outs : List Nat) : State → List Inst → State → Nat → Prop
  | nil (s : State) : Path outs s [] s 0
  | cons {s t u : State} {i : Inst} {tail : List Inst}
      {reads : List Read} {result : Value} {newFinal : Fin 16 → Bool}
      {essential : Bool} {cost : Nat}
      (event : Allowed outs s t i reads result newFinal essential)
      (rest : Path outs t tail u cost) : Path outs s (i :: tail) u (readCost reads + cost)

theorem occupied_step {outs : List Nat} {s t : State} {i : Inst} {reads : List Read}
    {result : Value} {fresh : Fin 16 → Bool} {essential : Bool}
    (edge : Allowed outs s t i reads result fresh essential) (cell : Fin 4) :
    occupied outs t cell ↔ occupied outs s cell ∨
      ∃ j, outAddr outs j = cellAddr cell ∧ fresh j = true := by
  obtain ⟨_, _, _, _, _, _, _, _, flags⟩ := edge
  simp only [occupied, flags, Bool.or_eq_true]
  constructor
  · rintro ⟨j, addr, done | new⟩
    · exact Or.inl ⟨j, addr, done⟩
    · exact Or.inr ⟨j, addr, new⟩
  · rintro (⟨j, addr, done⟩ | ⟨j, addr, new⟩)
    · exact ⟨j, addr, Or.inl done⟩
    · exact ⟨j, addr, Or.inr new⟩

theorem run_maps {outs : List Nat} {m f : Mem} {c cf fc : Nat} {ops : List Inst}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hr : runOps m c ops = some (f, cf))
    (hc : collectOutputs f cf outs = some (expectedMatmulOutputs 4, fc)) :
    Path outs (observe outs m ops) ops (observe outs f []) (sumList instReadCost ops) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact .nil _
  | cons i tail ih =>
    cases hs : stepInst m c i with
    | none => simp [runOps, hs] at hr
    | some pair =>
      obtain ⟨n, d⟩ := pair
      have ht : runOps n d tail = some (f, cf) := by simpa [runOps, hs] using hr
      obtain ⟨reads, _, _, hmap, hsrc, _⟩ := step_maps (qLiveExactBefore n tail outs) hd hs ht hc
      rw [sumList_cons, ← readCost_of_sources hsrc]
      exact .cons hmap (ih (stepInst_preserves_validDeg hd hs) ht)

theorem initial_finalized (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (j : Fin 16) :
    permanent p.outputs p.ops j = false := by
  cases h : permanent p.outputs p.ops j
  · rfl
  · have hval := final_lookup hr hc h
    exact False.elim (final_nonzero j (initMem_validDeg_and_qZero p.inputs _ _ hval).2)

theorem program_maps (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ start finish : State,
      (∀ cell v, start.cells cell = some v → v.quadratic = false ∧ v.alternating = tag qZero) ∧
      (∀ j, start.finalized j = false) ∧
      Path p.outputs start p.ops finish (sumList instReadCost p.ops) ∧
      ∀ j, finish.finalized j = true ∧ CanRead p.outputs finish (outAddr p.outputs j) (expectedValue j) := by
  obtain ⟨_, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  let init := List.zip p.inputs (symbolicInputs 4)
  refine ⟨observe p.outputs init p.ops, observe p.outputs f [], ?_, ?_, ?_, ?_⟩
  · intro cell v hv
    cases hm : memGet init (cellAddr cell) with
    | none =>
      change (memGet init (cellAddr cell)).map observeValue = some v at hv
      simp [hm] at hv
    | some w =>
      change (memGet init (cellAddr cell)).map observeValue = some v at hv
      simp only [hm, Option.map_some, Option.some.injEq] at hv
      subst v
      have hz := (initMem_validDeg_and_qZero p.inputs _ _ hm).2
      exact ⟨observeValue_quad_false.mpr hz, congrArg tag hz⟩
  · exact initial_finalized p hr hc
  · exact run_maps (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) hr hc
  · intro j
    have hp : permanent p.outputs [] j = true := by simp [permanent]
    have hrun : runOps f cf [] = some (f, cf) := rfl
    have hl := final_lookup hrun hc hp
    exact ⟨hp, expected_observed j ▸ read_observed hrun hc hl⟩

/-- Outputs are read after the path. Their charges are included in the static cost. -/
theorem path_price (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ start finish charge, Path p.outputs start p.ops finish charge ∧
      (∀ j, finish.finalized j = true ∧ CanRead p.outputs finish (outAddr p.outputs j)
        (expectedValue j)) ∧ charge + sumList addrCost p.outputs = p.cost := by
  obtain ⟨start, finish, _, _, path, exits⟩ := program_maps p hv
  refine ⟨start, finish, _, path, exits, ?_⟩
  simp [Program.cost, foldl_add_eq_sumList]

end Matmul4x4.Proofs.OrderedResidency
