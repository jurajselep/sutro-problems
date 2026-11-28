import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.OperandWindows
open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse LoomisWhitney

/-- Above-tier reads that can directly change the linear span of the cheap cells. -/
def importPorts (S : Nat) (i : Inst) : List Nat :=
  if !isMulInst i && decide (instDst i ≤ S) then
    (instSrcs i).filter (fun a => decide (S < a))
  else []

def importCount (S : Nat) (ops : List Inst) : Nat :=
  sumList (fun i => (importPorts S i).length) ops

private def portVecs (m : Mem) (srcs : List Nat) : List LinVec :=
  srcs.filterMap (fun a => (memGet m a).map lOfPoly)

/-- The linear directions actually read from cheap cells at products in the window. -/
def demands (S : Nat) (m : Mem) : List Inst → List LinVec
  | [] => []
  | i :: ops =>
    (if isMulInst i then portVecs m ((instSrcs i).filter (fun a => decide (a ≤ S))) else []) ++
      (match stepInst m 0 i with
       | some (m', _) => demands S m' ops
       | none => [])

private def SpansCheap (S : Nat) (m : Mem) (gs : List LinVec) : Prop :=
  ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → InSpan linXorMod gs (lOfPoly v)

private theorem span_append {gs : List LinVec} (extra : List LinVec) {u : LinVec}
    (h : InSpan linXorMod gs u) : InSpan linXorMod (gs ++ extra) u :=
  inSpan_mono linXorMod gs (fun _ hg => inSpan_mem linXorMod _ (List.mem_append_left _ hg)) h

private theorem step_span {S : Nat} {i : Inst} {m m' : Mem} {c c' : Nat} {gs : List LinVec}
    (hs : stepInst m c i = some (m', c'))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hg : SpansCheap S m gs) :
    SpansCheap S m' (gs ++ portVecs m (importPorts S i)) := by
  intro a v ha hcheap hv
  by_cases he : a = instDst i
  · subst a
    have hsource : ∀ s ∈ instSrcs i, ∀ w, memGet m s = some w →
        isMulInst i = false →
        InSpan linXorMod (gs ++ portVecs m (importPorts S i)) (lOfPoly w) := by
      intro s hsrc w hw hn
      by_cases hsc : s ≤ S
      · exact span_append _ (hg s w ((stepInst_srcs_pos hs).2 s hsrc).1 hsc hw)
      · apply inSpan_mem linXorMod
        apply List.mem_append_right
        apply List.mem_filterMap.mpr
        refine ⟨s, ?_, by simp [hw]⟩
        simpa [importPorts, hn, hcheap, Nat.lt_of_not_ge hsc] using hsrc
    cases i with
    | copy d s =>
      obtain ⟨u, hu, rfl⟩ := stepInst_copy_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      exact hsource s (by simp [instSrcs]) u hu rfl
    | add d s t =>
      obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      rw [lOfPoly_polyAdd]
      exact inSpan_add linXorMod _ (hsource s (by simp [instSrcs]) u hu rfl)
        (hsource t (by simp [instSrcs]) w hw rfl)
    | sub d s t =>
      obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      rw [lOfPoly_polySub]
      exact inSpan_add linXorMod _ (hsource s (by simp [instSrcs]) u hu rfl)
        (hsource t (by simp [instSrcs]) w hw rfl)
    | mul d s t =>
      obtain ⟨u, w, z, hu, hw, hz, rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      rw [(polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hz).2.1]
      exact inSpan_zero linXorMod _
  · rw [stepInst_other_eq hs he] at hv
    exact span_append _ (hg a v ha hcheap hv)

private theorem scan (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (gs : List LinVec) (hg : SpansCheap S m gs) :
    ∃ extra : List LinVec, extra.length ≤ importCount S ops ∧
      ∀ u ∈ demands S m ops, InSpan linXorMod (gs ++ extra) u := by
  induction ops generalizing m c gs with
  | nil => exact ⟨[], by simp [importCount, sumList], by simp [demands]⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => rw [hs] at hr; cases hr
    | some pair =>
      obtain ⟨m', c'⟩ := pair
      rw [hs] at hr
      obtain ⟨c0, hzero⟩ := stepInst_zero_of_some hs
      let fresh := portVecs m (importPorts S i)
      obtain ⟨tail, hlen, htail⟩ :=
        ih hr (stepInst_preserves_validDeg hd hs) (gs ++ fresh) (step_span hs hd hg)
      refine ⟨fresh ++ tail, ?_, ?_⟩
      · have hf := List.length_filterMap_le (fun a => (memGet m a).map lOfPoly) (importPorts S i)
        simp only [importCount, sumList_cons, List.length_append] at *
        change fresh.length ≤ (importPorts S i).length at hf
        omega
      · intro u hu
        simp only [demands, hzero, List.mem_append] at hu
        rcases hu with hh | ht
        · split at hh
          · obtain ⟨s, hm, hv⟩ := List.mem_filterMap.mp hh
            obtain ⟨hsrc, hcheap⟩ := List.mem_filter.mp hm
            obtain ⟨hpos, v, hget⟩ := (stepInst_srcs_pos hs).2 s hsrc
            simp only [hget, Option.map_some, Option.some.injEq] at hv
            rw [← hv]
            exact span_append _ (hg s v hpos (of_decide_eq_true hcheap) hget)
          · simp at hh
        · simpa only [List.append_assoc] using htail u ht

/-- Arbitrary linear recomputations are already in the span generated by the
starting cheap cells and the actual above-tier imports into those cells. -/
theorem window_span (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ extra : List LinVec, extra.length ≤ importCount S ops ∧
      ∀ u ∈ demands S m ops, InSpan linXorMod (scratchInitVecs S m ++ extra) u := by
  exact scan S ops hr hd _ (fun a v ha hcheap hv =>
    inSpan_mem linXorMod _ (mem_scratchInitVecs S m ha hcheap hv))

/-- A basis certificate for independent directions in the span of the product demands. -/
def ContainsPivots (ds : List LinVec) (k : Nat) : Prop :=
  ∃ basis : List LinVec, basis.length = k ∧
    (∀ v ∈ basis, InSpan linXorMod ds v) ∧
    ∃ evalBit : Nat → LinVec → Bool,
      (∀ j, evalBit j vZero = false) ∧
      (∀ j x y, evalBit j (vAdd x y) = bxor (evalBit j x) (evalBit j y)) ∧
      ∀ i j, i < k → j < k → evalBit j (nthDef vZero basis i) = (i == j)

private theorem pivots_bound {ds gs : List LinVec} {k : Nat}
    (hp : ContainsPivots ds k) (hspan : ∀ v ∈ ds, InSpan linXorMod gs v) :
    k ≤ gs.length := by
  obtain ⟨basis, rfl, hb, evaluate, hz, hadd, hpiv⟩ := hp
  exact pivots_le_length linXorMod gs basis evaluate hz hadd hpiv
    (fun v hv => inSpan_mono linXorMod ds hspan (hb v hv))

/-- Each above-tier import pays for at most one dimension beyond the initial capacity. -/
theorem window_budget {S k : Nat} {ops : List Inst} {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hp : ContainsPivots (demands S m ops) k) :
    k - S ≤ importCount S ops := by
  obtain ⟨extra, hlen, hspan⟩ := window_span S ops hr hd
  have hbase := scratchInitVecs_len_le S m
  have hb := pivots_bound hp hspan
  rw [List.length_append] at hb
  omega

/-- Each block specifies a lower bound on the rank of its cheap product operands.
Blocks with demand zero may cover arbitrary gaps between measured windows. -/
def Certified (S : Nat) (m : Mem) (c : Nat) : List (List Inst × Nat) → Prop
  | [] => True
  | (ops, k) :: blocks =>
    ContainsPivots (demands S m ops) k ∧
    ∃ m' c', runOps m c ops = some (m', c') ∧ Certified S m' c' blocks

theorem partition_budget (S : Nat) (blocks : List (List Inst × Nat))
    {m : Mem} {c : Nat} (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : Certified S m c blocks) :
    sumList (fun b => b.2 - S) blocks ≤ importCount S (blocks.flatMap Prod.fst) := by
  induction blocks generalizing m c with
  | nil => simp [sumList, importCount]
  | cons b blocks ih =>
    obtain ⟨hp, m', c', hr, hc'⟩ := hc
    have hb := window_budget hr hd hp
    have ht := ih (runOps_preserves_validDeg b.1 hr hd) hc'
    simp only [sumList_cons, List.flatMap_cons, importCount, sumList_append] at *
    omega

theorem valid_partition_budget (p : Program)
    (S : Nat) (blocks : List (List Inst × Nat))
    (hop : blocks.flatMap Prod.fst = p.ops)
    (hc : Certified S (List.zip p.inputs (symbolicInputs 4)) 0 blocks) :
    sumList (fun b => b.2 - S) blocks ≤ importCount S p.ops := by
  rw [← hop]
  exact partition_budget S blocks (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc

private theorem filter_gt_len (S : Nat) (xs : List Nat) :
    (xs.filter (fun a => decide (S < a))).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold countGt at ih ⊢
    by_cases h : S < a
    · rw [filter_cons_pos (fun a => decide (S < a)) _ _ (decide_eq_true h)]
      simp only [List.length_cons, sumList_cons, b2n_decide_pos h, ih, Nat.add_comm]
    · rw [filter_cons_neg (fun a => decide (S < a)) _ _ (decide_eq_false h)]
      simp only [sumList_cons, b2n_decide_neg h, Nat.zero_add, ih]

/-- The import budget is a subcount of above-tier nonproduct reads. -/
theorem importCount_le_nonMul (S : Nat) (ops : List Inst) :
    importCount S ops ≤
      sumList (fun i => if isMulInst i then 0 else countGt S (instSrcs i)) ops := by
  apply sumList_le
  intro i _
  cases h : isMulInst i
  · by_cases hd : instDst i ≤ S
    · simp [importPorts, h, hd, filter_gt_len]
    · simp [importPorts, h, hd]
  · simp [importPorts, h]

/-- All discarded starting cells have zero linear component. The same
physical port count bounds the rank of the window after discarding them. -/
theorem reserved_cells_budget {S k : Nat} {ops : List Inst}
    {m f : Mem} {c cf : Nat} (discard : Nat → Bool)
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hzero : ∀ a v, discard a = true → memGet m a = some v → lOfPoly v = vZero)
    (hp : ContainsPivots (demands S m ops) k) :
    k - (S - ((List.range S).map (· + 1)).countP discard) ≤ importCount S ops := by
  let cells := (List.range S).map (· + 1)
  let kept := cells.filter (fun a => !discard a)
  let gs := portVecs m kept
  have cellLen : cells.length = S := by simp [cells]
  have countSplit (xs : List Nat) :
      xs.length = xs.countP discard + xs.countP (fun a => !discard a) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases h : discard x <;> simp [h] <;> omega
  have split := countSplit cells
  have keptLen : kept.length = cells.countP (fun a => !discard a) :=
    List.countP_eq_length_filter.symm
  have gsLen : gs.length ≤ kept.length :=
    List.length_filterMap_le (fun a => (memGet m a).map lOfPoly) kept
  have hspan : SpansCheap S m gs := by
    intro a v ha hcheap hv
    cases drop : discard a with
    | true =>
      rw [hzero a v drop hv]
      exact inSpan_zero linXorMod _
    | false =>
      have slot : a - 1 < S := by omega
      have cell : a ∈ cells := List.mem_map.mpr
        ⟨a - 1, List.mem_range.mpr slot, by omega⟩
      exact inSpan_mem linXorMod _ (List.mem_filterMap.mpr
        ⟨a, List.mem_filter.mpr ⟨cell, by simp [drop]⟩, by simp [hv]⟩)
  obtain ⟨extra, hlen, htarget⟩ := scan S ops hr hd gs hspan
  have hb := pivots_bound hp htarget
  rw [List.length_append] at hb
  change k - (S - cells.countP discard) ≤ importCount S ops
  omega

/-- Occupying a cheap cell with a zero linear component removes one starting
dimension. Any later reconstruction must use the remaining span or an import. -/
theorem reserved_cell_budget {S k dead : Nat} {ops : List Inst}
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hpos : 1 ≤ dead) (hcheap : dead ≤ S)
    (hzero : ∀ v, memGet m dead = some v → lOfPoly v = vZero)
    (hp : ContainsPivots (demands S m ops) k) :
    k - (S - 1) ≤ importCount S ops := by
  let cells := (List.range S).map (· + 1)
  have hcell : ∀ a, 1 ≤ a → a ≤ S → a ∈ cells := by
    intro a ha hle
    exact List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩
  let gs := portVecs m (cells.erase dead)
  have hgs : gs.length ≤ S - 1 := by
    have hf := List.length_filterMap_le (fun a => (memGet m a).map lOfPoly) (cells.erase dead)
    rw [List.length_erase_of_mem (hcell dead hpos hcheap)] at hf
    simpa [gs, cells, portVecs] using hf
  have hspan : SpansCheap S m gs := by
    intro a v ha hle hv
    by_cases he : a = dead
    · subst a
      rw [hzero v hv]
      exact inSpan_zero linXorMod _
    · exact inSpan_mem linXorMod _ (List.mem_filterMap.mpr
        ⟨a, List.mem_erase_of_ne he |>.mpr (hcell a ha hle), by simp [hv]⟩)
  obtain ⟨extra, hlen, htarget⟩ := scan S ops hr hd gs hspan
  have hb := pivots_bound hp htarget
  rw [List.length_append] at hb
  omega

/-- Immediately after a product to a cheap destination, a rank-four interval
of later cheap operands forces a slow source read into the cheap bank. -/
theorem cheap_product_budget {S k d a b : Nat} {ops : List Inst}
    {m mid f : Mem} {c cm cf : Nat}
    (hs : stepInst m c (.mul d a b) = some (mid, cm))
    (hr : runOps mid cm ops = some (f, cf))
    (hd : ∀ x v, memGet m x = some v → ValidDeg v)
    (hcheap : d ≤ S)
    (hp : ContainsPivots (demands S mid ops) k) :
    k - (S - 1) ≤ importCount S ops := by
  have hmid := stepInst_preserves_validDeg hd hs
  have hpos : 1 ≤ d := (stepInst_srcs_pos hs).1
  apply reserved_cell_budget hr hmid hpos hcheap _ hp
  intro v hv
  obtain ⟨u, w, z, hu, hw, hz, rfl⟩ := stepInst_mul_inv hs
  rw [memGet_memSet_eq] at hv
  simp only [Option.some.injEq] at hv
  rw [← hv]
  exact (polyMulChecked_props (hd a u hu) (hd b w hw) hz).2.1

end Matmul4x4.Proofs.OperandWindows
