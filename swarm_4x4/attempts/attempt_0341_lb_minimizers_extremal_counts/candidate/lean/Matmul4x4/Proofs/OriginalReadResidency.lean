import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.OriginalReadResidency

open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime LoomisWhitney FourUse

abbrev Slots := Fin 32 → Bool
abbrev Credits := Fin 32 → Nat

structure State (capacity : Nat) where
  cells : Fin capacity → Option Bool
  original : Slots
  credit : Credits
  final : Fin 16 → Bool

abbrev Read := Nat × Bool

def addr {capacity : Nat} (cell : Fin capacity) := cell.val + 1

def occupied (outputs : List Nat) {capacity : Nat} (s : State capacity) (cell : Fin capacity) :
    Prop :=
  ∃ j, nthDef 0 outputs j.val = addr cell ∧ s.final j = true

def delta (a : Nat) (original : Bool) (i : Inst) : Nat :=
  if original then
    (if isMulInst i then 1 else 4) * (instSrcs i).count a
  else 0

def update (inputs : List Nat) (original : Slots) (credit : Credits) (i : Inst) : Credits :=
  fun j => min 4 (credit j + delta (nthDef 0 inputs j.val) (original j) i)

/-- Local conditions on the alternating-quadratic flags of an instruction. -/
def Shape : Inst → List Read → Bool → Prop
  | .copy _ _, [(_, q)], result => result = q
  | .add _ a b, [(_, q), (_, r)], result
  | .sub _ a b, [(_, q), (_, r)], result =>
    result = true → (q = true ∨ r = true) ∧ a ≠ b
  | .mul _ a b, [(_, q), (_, r)], result =>
    result = true → q = false ∧ r = false ∧ a ≠ b
  | _, _, _ => False

/-- Read from the old cells before evicting the destination version. The write
may lock its output cell, and an overwritten input must already have full credit. -/
def Step (inputs outputs : List Nat) {capacity : Nat} (s t : State capacity)
    (i : Inst) (reads : List Read) (result : Bool) : Prop :=
  reads.map Prod.fst = instSrcs i ∧ Shape i reads result ∧
  (∀ r ∈ reads, ∀ cell, addr cell = r.1 → s.cells cell = some r.2) ∧
  (∀ r ∈ reads, ∀ j, nthDef 0 outputs j.val = r.1 → s.final j = true → r.2 = true) ∧
  (∀ j, nthDef 0 outputs j.val = instDst i → s.final j = false) ∧
  (∀ j, t.final j = (s.final j ||
    ((nthDef 0 outputs j.val == instDst i) && t.final j))) ∧
  (∀ j, t.final j = true → s.final j = false → result = true) ∧
  (∀ cell, t.cells cell = if addr cell = instDst i then some result else s.cells cell) ∧
  (∀ j, t.original j = (s.original j && !(nthDef 0 inputs j.val == instDst i))) ∧
  t.credit = update inputs s.original s.credit i ∧
  (∀ j, nthDef 0 inputs j.val = instDst i → t.credit j = 4)

theorem occupied_step {inputs outputs : List Nat} {capacity : Nat}
    {s t : State capacity} {i : Inst} {reads : List Read} {result : Bool}
    (h : Step inputs outputs s t i reads result) (cell : Fin capacity) :
    occupied outputs t cell ↔ occupied outputs s cell ∨
      (addr cell = instDst i ∧ occupied outputs t cell) := by
  obtain ⟨_, _, _, _, _, final, _⟩ := h
  constructor
  · rintro ⟨j, a, done⟩
    have update := final j
    rw [done] at update
    have hu := update.symm
    rw [Bool.or_eq_true, Bool.and_eq_true] at hu
    rcases hu with old | ⟨atDst, _⟩
    · exact Or.inl ⟨j,a,old⟩
    · exact Or.inr ⟨a.symm.trans (beq_iff_eq.mp atDst), j, a, done⟩
  · rintro (⟨j,a,old⟩ | ⟨_,hnew⟩)
    · refine ⟨j,a,?_⟩
      rw [final j, old, Bool.true_or]
    · exact hnew

theorem edge_price {inputs outputs : List Nat} {capacity : Nat}
    {s t : State capacity} {i : Inst} {reads : List Read} {result : Bool}
    (h : Step inputs outputs s t i reads result) :
    sumList (addrCost ∘ Prod.fst) reads = instReadCost i := by
  rw [instReadCost_eq_sumList, ← h.1]
  clear h
  induction reads with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons, sumList_cons, Function.comp_apply] at ih ⊢
    rw [ih]

def finished (outputs : List Nat) (tail : List Inst) (j : Fin 16) : Bool :=
  !(tail.map instDst).contains (nthDef 0 outputs j.val)

def original (inputs written : List Nat) (j : Fin 32) : Bool :=
  !written.contains (nthDef 0 inputs j.val)

noncomputable def quad (v : Poly) : Bool :=
  @decide _ (Classical.propDecidable (isQNonZero v))

noncomputable def observe (capacity : Nat) (inputs outputs : List Nat) (m : Mem)
    (written : List Nat) (credit : Credits) (tail : List Inst) : State capacity :=
  ⟨fun cell => (memGet m (addr cell)).map quad,
    original inputs written, credit, finished outputs tail⟩

private theorem expected_quad (j : Fin 16) :
    isQNonZero (nthDef [] (expectedMatmulOutputs 4) j.val) := by
  have eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j.val) = cOutIdx j := by
    have h : j.val = 4 * (j.val / 4) + j.val % 4 := by omega
    conv => lhs; rw [h]
    exact qOfPoly_expected ⟨j.val / 4, by omega⟩ ⟨j.val % 4, by omega⟩
  intro hz
  have h := evalCOutPivot_cOutList j.val j.val j.isLt j.isLt
  unfold cOutList at h
  rw [nthDef_finList_map qZero cOutIdx j, ← eq, hz, evalCOutPivot_zero] at h
  simp at h

private theorem quad_expected (j : Fin 16) :
    quad (nthDef [] (expectedMatmulOutputs 4) j.val) = true :=
  @decide_eq_true _ (Classical.propDecidable _) (expected_quad j)

private theorem final_lookup {outputs : List Nat} {m f : Mem} {c cf fc : Nat}
    {tail : List Inst} (hr : runOps m c tail = some (f,cf))
    (hc : collectOutputs f cf outputs = some (expectedMatmulOutputs 4, fc))
    {j : Fin 16} (hj : finished outputs tail j = true) :
    memGet m (nthDef 0 outputs j.val) = some (nthDef [] (expectedMatmulOutputs 4) j.val) := by
  obtain ⟨hlen, _, hlookup⟩ := collectOutputs_props outputs hc
  have hn : nthDef 0 outputs j.val ∉ tail.map instDst := by simpa [finished] using hj
  rw [← runOps_not_dst_eq tail hr hn]
  exact hlookup j.val (by rw [hlen, expectedMatmulOutputs4_len]; exact j.isLt)

theorem exit_reads_map (capacity : Nat) (p : Program) {f : Mem} {cf fc : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,fc))
    (written : List Nat) (credit : Credits) (j : Fin 16) :
    let s := observe capacity p.inputs p.outputs f written credit []
    s.final j = true ∧ (∀ cell, addr cell = nthDef 0 p.outputs j.val →
      s.cells cell = some true) := by
  have h : finished p.outputs [] j = true := by simp [finished]
  have hl := final_lookup (show runOps f cf [] = some (f,cf) from rfl) hc h
  refine ⟨h, ?_⟩
  intro cell ha
  simp [observe, ha, hl, quad_expected]

private theorem destination_write {m n : Mem} {c d : Nat} {i : Inst}
    (hs : stepInst m c i = some (n,d)) :
    ∃ v, n = memSet m (instDst i) v := by
  cases i with
  | copy d a => obtain ⟨v, _, h⟩ := stepInst_copy_inv hs; exact ⟨v,h⟩
  | add d a b => obtain ⟨u,v,_,_,h⟩ := stepInst_add_inv hs; exact ⟨polyAdd u v,h⟩
  | sub d a b => obtain ⟨u,v,_,_,h⟩ := stepInst_sub_inv hs; exact ⟨polySub u v,h⟩
  | mul d a b => obtain ⟨_,_,v,_,_,_,h⟩ := stepInst_mul_inv hs; exact ⟨v,h⟩

theorem step_maps (capacity : Nat) (p : Program) (written : List Nat)
    (credit : Credits) {m n f : Mem} {c d cf fc : Nat} {i : Inst} {tail : List Inst}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c i = some (n,d)) (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, fc))
    (guard : ∀ j, nthDef 0 p.inputs j.val = instDst i →
      update p.inputs (original p.inputs written) credit i j = 4) :
    ∃ reads result,
      Step p.inputs p.outputs
        (observe capacity p.inputs p.outputs m written credit (i :: tail))
        (observe capacity p.inputs p.outputs n (instDst i :: written)
          (update p.inputs (original p.inputs written) credit i) tail)
        i reads result := by
  obtain ⟨v, hn⟩ := destination_write hs
  have hrun : runOps m c (i :: tail) = some (f,cf) := by simp [runOps, hs, ht]
  let reads := (instSrcs i).map fun a => (a, quad ((memGet m a).getD []))
  refine ⟨reads, quad v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, guard⟩
  · simp [reads, List.map_map, Function.comp_def]
  · have qtrue (w : Poly) : quad w = true ↔ isQNonZero w := by
      simp [quad]
    have qfalse (w : Poly) : quad w = false ↔ qOfPoly w = qZero := by
      by_cases h : qOfPoly w = qZero
      · have hf : quad w = false :=
          @decide_eq_false _ (Classical.propDecidable _) (fun hn => hn h)
        simp [h, hf]
      · have ht : quad w = true := (qtrue w).mpr h
        simp [h, ht]
    have add_shape (a b : Nat) (u w : Poly) (hu : memGet m a = some u)
        (hw : memGet m b = some w) (eq : qOfPoly v = qAdd (qOfPoly u) (qOfPoly w))
        (hv : quad v = true) : (quad u = true ∨ quad w = true) ∧ a ≠ b := by
      have hne := (qtrue _).mp hv
      constructor
      · cases h₁ : quad u <;> cases h₂ : quad w <;> simp
        exact hne (by rw [eq, (qfalse _).mp h₁, (qfalse _).mp h₂]; rfl)
      · intro hab
        rw [hab, hw, Option.some.injEq] at hu
        apply hne
        rw [eq, hu]
        funext x y
        change bxor _ _ = false
        cases qOfPoly u x y <;> rfl
    cases i with
    | copy d a =>
      obtain ⟨u, hu, hm⟩ := stepInst_copy_inv hs
      have ev : v = u := by
        have h := congrArg (fun mem => memGet mem d) (hn.symm.trans hm)
        simpa [instDst, memGet_memSet_eq] using h
      simp [reads, instSrcs, Shape, hu, ev]
    | add d a b =>
      obtain ⟨u, w, hu, hw, hm⟩ := stepInst_add_inv hs
      have ev : v = polyAdd u w := by
        have h := congrArg (fun mem => memGet mem d) (hn.symm.trans hm)
        simpa [instDst, memGet_memSet_eq] using h
      simpa [reads, instSrcs, Shape, hu, hw] using
        add_shape a b u w hu hw (ev ▸ qOfPoly_polyAdd u w)
    | sub d a b =>
      obtain ⟨u, w, hu, hw, hm⟩ := stepInst_sub_inv hs
      have ev : v = polySub u w := by
        have h := congrArg (fun mem => memGet mem d) (hn.symm.trans hm)
        simpa [instDst, memGet_memSet_eq] using h
      simpa [reads, instSrcs, Shape, hu, hw] using
        add_shape a b u w hu hw (ev ▸ qOfPoly_polySub u w)
    | mul d a b =>
      obtain ⟨u,w,prod,hu,hw,hp,hm⟩ := stepInst_mul_inv hs
      have ev : v = prod := by
        have h := congrArg (fun mem => memGet mem d) (hn.symm.trans hm)
        simpa [instDst, memGet_memSet_eq] using h
      obtain ⟨_, _, htag, hquad⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hp
      simp only [reads, instSrcs, List.map_cons, List.map_nil, Shape, hu, hw, Option.getD_some, ev]
      intro hresult
      have active := (qtrue _).mp hresult
      obtain ⟨hu0, hw0⟩ := hquad active
      refine ⟨(qfalse _).mpr hu0, (qfalse _).mpr hw0, ?_⟩
      intro hab
      rw [hab, hw, Option.some.injEq] at hu
      exact active (by rw [htag, hu, wedge_self])
  · intro r hr cell ha
    obtain ⟨a, hsrc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, hw⟩ := ((stepInst_srcs_pos hs).2 a hsrc).2
    simp [observe, ha, hw]
  · intro r hr j he hfin
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    change nthDef 0 p.outputs j.val = a at he
    change quad ((memGet m a).getD []) = true
    rw [← he, final_lookup hrun hc hfin]
    exact quad_expected j
  · intro j hj
    simp [observe, finished, hj]
  · intro j
    by_cases h : nthDef 0 p.outputs j.val = instDst i <;>
      simp [observe, finished, h]
  · intro j hnew hold
    have he : nthDef 0 p.outputs j.val = instDst i := by
      by_cases h : nthDef 0 p.outputs j.val = instDst i
      · exact h
      · have hsame : finished p.outputs (i :: tail) j = finished p.outputs tail j := by
          simp [finished, h]
        change finished p.outputs (i :: tail) j = false at hold
        change finished p.outputs tail j = true at hnew
        rw [hsame, hnew] at hold
        cases hold
    have h := final_lookup ht hc hnew
    rw [hn, he, memGet_memSet_eq, Option.some.injEq] at h
    rw [h]
    exact quad_expected j
  · intro cell
    by_cases h : addr cell = instDst i
    · simp [observe, hn, h, memGet_memSet_eq]
    · simp [observe, hn, h, memGet_memSet_ne _ _ h]
  · intro j
    by_cases h : nthDef 0 p.inputs j.val = instDst i <;>
      simp [observe, original, h]


private theorem hit_count (a : Nat) (written srcs : List Nat) :
    unwAddrHits a written srcs = if a ∈ written then 0 else srcs.count a := by
  induction srcs with
  | nil => simp [unwAddrHits, sumList]
  | cons s srcs ih =>
    by_cases hw : a ∈ written
    · simp [unwAddrHits, sumList, hw, b2n] at ih ⊢
      exact ih
    · by_cases he : s = a
      · subst s
        simp [unwAddrHits, sumList, hw, b2n] at ih ⊢
        omega
      · simpa [unwAddrHits, sumList, hw, he, Ne.symm he, b2n, List.count_cons] using ih

private noncomputable def future (a : Nat) (m : Mem) (written : List Nat)
    (tail : List Inst) : Nat :=
  4 * traceUnwNonMulHits a m written tail + traceUnwMulHits a m written tail

private theorem future_written (a : Nat) (m : Mem) (written : List Nat) (tail : List Inst)
    (hw : a ∈ written) : future a m written tail = 0 := by
  have both : traceUnwNonMulHits a m written tail = 0 ∧
      traceUnwMulHits a m written tail = 0 := by
    induction tail generalizing m written with
    | nil => simp [traceUnwNonMulHits, traceUnwMulHits]
    | cons i tail ih =>
      cases hs : stepInst m 0 i with
      | none => simp [traceUnwNonMulHits, traceUnwMulHits, hs, hit_count, hw]
      | some mc =>
        obtain ⟨m',c'⟩ := mc
        have h := ih m' (instDst i :: written) (List.mem_cons_of_mem _ hw)
        simp [traceUnwNonMulHits, traceUnwMulHits, hs, hit_count, hw, h]
  simp [future, both]

private theorem future_step (inputs written : List Nat) (j : Fin 32)
    {m n : Mem} {c d : Nat} {i : Inst} {tail : List Inst}
    (hs : stepInst m c i = some (n,d)) :
    let a := nthDef 0 inputs j.val
    future a m written (i :: tail) =
      delta a (original inputs written j) i + future a n (instDst i :: written) tail := by
  dsimp only
  obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
  by_cases hw : nthDef 0 inputs j.val ∈ written <;>
    cases hm : isMulInst i <;>
    simp [future, traceUnwNonMulHits, traceUnwMulHits, hs0, hit_count, delta, original, hw, hm] <;>
    omega

inductive Path (inputs outputs : List Nat) (capacity : Nat) :
    State capacity → List Inst → State capacity → Prop
  | nil (s) : Path inputs outputs capacity s [] s
  | cons {s t u i tail reads result} :
      Step inputs outputs s t i reads result → Path inputs outputs capacity t tail u →
      Path inputs outputs capacity s (i :: tail) u

private theorem path_maps (capacity : Nat) (p : Program) (tail : List Inst)
    {m f : Mem} {c cf fc : Nat} (written : List Nat) (credit : Credits)
    (hr : runOps m c tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,fc))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (enough : ∀ j, 4 ≤ credit j + future (nthDef 0 p.inputs j.val) m written tail)
    (bounded : ∀ j, credit j ≤ 4) :
    ∃ u, Path p.inputs p.outputs capacity
      (observe capacity p.inputs p.outputs m written credit tail) tail u ∧
      (∀ j, u.credit j = 4) ∧ (∀ j, u.final j = true) := by
  induction tail generalizing m c written credit with
  | nil =>
    refine ⟨_, Path.nil _, ?_, ?_⟩
    · intro j
      have h := enough j
      simp [future, traceUnwNonMulHits, traceUnwMulHits] at h
      exact Nat.le_antisymm (bounded j) h
    · simp [observe, finished]
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => rw [hs] at hr; cases hr
    | some next =>
      obtain ⟨n,d⟩ := next
      rw [hs] at hr
      let newCredit := update p.inputs (original p.inputs written) credit i
      have hnext (j : Fin 32) :
          4 ≤ newCredit j + future (nthDef 0 p.inputs j.val) n (instDst i :: written) tail := by
        have h := enough j
        rw [future_step p.inputs written j hs] at h
        unfold newCredit update
        omega
      have guard (j : Fin 32) (hj : nthDef 0 p.inputs j.val = instDst i) : newCredit j = 4 := by
        have h := hnext j
        rw [hj, future_written _ _ _ _ (by simp)] at h
        exact Nat.le_antisymm (Nat.min_le_left ..) (by omega)
      obtain ⟨reads,result,hs'⟩ := step_maps capacity p written credit hd hs hr hc guard
      obtain ⟨u,path,hu,hfinal⟩ := ih (instDst i :: written) newCredit hr (stepInst_preserves_validDeg hd hs) hnext
        (fun _ => Nat.min_le_left ..)
      exact ⟨u, Path.cons hs' path, hu, hfinal⟩

/-- Every valid concrete execution has a path from zero read credit. Every
input must receive four credits before its first overwrite or program exit. -/
theorem program_maps (capacity : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let s := observe capacity p.inputs p.outputs (List.zip p.inputs (symbolicInputs 4))
      [] (fun _ => 0) p.ops
    ∃ u, Path p.inputs p.outputs capacity s p.ops u ∧
      (∀ j, s.final j = false) ∧ (∀ j, u.credit j = 4) ∧ (∀ j, u.final j = true) := by
  obtain ⟨hlen,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  obtain ⟨u,path,hcredit,hfinal⟩ := path_maps capacity p p.ops [] (fun _ => 0) hr hc
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
    (fun j => by simpa [future] using unw_input_4read p hlen hr hc j) (fun _ => by decide)
  refine ⟨u,path,?_,hcredit,hfinal⟩
  intro j
  cases h : finished p.outputs p.ops j
  · exact h
  · have hl := final_lookup hr hc h
    exact False.elim (expected_quad j (initMem_validDeg_and_qZero p.inputs _ _ hl).2)

end Matmul4x4.Proofs.OriginalReadResidency
