import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.JointOperandWindows

open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse LoomisWhitney
open DependencyPaths (portSpace)

/-- A mod-two observation of the entire cell. Different coordinates may inspect
linear or quadratic coefficients of the same cell. -/
structure Projection where
  observe : Poly → Nat → Bool
  add : ∀ x y, observe (polyAdd x y) = portSpace.add (observe x) (observe y)
  sub : ∀ x y, observe (polySub x y) = portSpace.add (observe x) (observe y)

def importPorts (S : Nat) (i : Inst) : List Nat :=
  if !isMulInst i && decide (instDst i ≤ S) then
    (instSrcs i).filter (fun a => decide (S < a))
  else []

def importCount (S : Nat) (ops : List Inst) : Nat :=
  sumList (fun i => (importPorts S i).length) ops

private def portValues (m : Mem) (srcs : List Nat) : List Poly :=
  srcs.filterMap (memGet m)

/-- All operands actually read from the cheap cells. ADD and SUB can require
pending products to share those cells with the linear operands of MUL.
The terminal ports allow the last window to include the actual output reads. -/
def demands (S : Nat) (outs : List Nat) (m : Mem) : List Inst → List Poly
  | [] => portValues m (outs.filter (fun a => decide (1 ≤ a ∧ a ≤ S)))
  | i :: ops =>
    portValues m ((instSrcs i).filter (fun a => decide (a ≤ S))) ++
      (match stepInst m 0 i with
       | some (m', _) => demands S outs m' ops
       | none => [])

/-- Every cheap product written in the window is a possible new generator,
including a redundant multiplication that recomputes an earlier value. -/
def births (S : Nat) (m : Mem) : List Inst → List Poly
  | [] => []
  | i :: ops =>
    match stepInst m 0 i with
    | none => []
    | some (m', _) =>
      (if isMulInst i && decide (instDst i ≤ S)
       then portValues m' [instDst i] else []) ++ births S m' ops

private def SpansCheap (P : Projection) (S : Nat) (m : Mem)
    (gs : List (Nat → Bool)) : Prop :=
  ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → InSpan portSpace gs (P.observe v)

private theorem span_append {gs : List (Nat → Bool)} (extra : List (Nat → Bool))
    {u : Nat → Bool} (h : InSpan portSpace gs u) : InSpan portSpace (gs ++ extra) u :=
  inSpan_mono portSpace gs (fun _ hg => inSpan_mem portSpace _ (List.mem_append_left _ hg)) h

private theorem step_span (P : Projection) {S : Nat} {i : Inst} {m m' : Mem}
    {c c' : Nat} {gs : List (Nat → Bool)}
    (hs : stepInst m c i = some (m', c'))
    (hbirth : ∀ v, isMulInst i = true → instDst i ≤ S →
      memGet m' (instDst i) = some v → P.observe v = portSpace.zero)
    (hg : SpansCheap P S m gs) :
    SpansCheap P S m' (gs ++ (portValues m (importPorts S i)).map P.observe) := by
  intro a v ha hcheap hv
  by_cases he : a = instDst i
  · subst a
    have hsource : ∀ s ∈ instSrcs i, ∀ w, memGet m s = some w →
        isMulInst i = false →
        InSpan portSpace (gs ++ (portValues m (importPorts S i)).map P.observe) (P.observe w) := by
      intro s hsrc w hw hn
      by_cases hsc : s ≤ S
      · exact span_append _ (hg s w ((stepInst_srcs_pos hs).2 s hsrc).1 hsc hw)
      · apply inSpan_mem portSpace
        apply List.mem_append_right
        apply List.mem_map_of_mem
        apply List.mem_filterMap.mpr
        refine ⟨s, ?_, hw⟩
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
      rw [P.add]
      exact inSpan_add portSpace _ (hsource s (by simp [instSrcs]) u hu rfl)
        (hsource t (by simp [instSrcs]) w hw rfl)
    | sub d s t =>
      obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      rw [P.sub]
      exact inSpan_add portSpace _ (hsource s (by simp [instSrcs]) u hu rfl)
        (hsource t (by simp [instSrcs]) w hw rfl)
    | mul d s t =>
      rw [hbirth v rfl hcheap hv]
      exact inSpan_zero portSpace _
  · rw [stepInst_other_eq hs he] at hv
    exact span_append _ (hg a v ha hcheap hv)

private theorem scan (P : Projection) (S : Nat) (outs : List Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hb : ∀ v ∈ births S m ops, P.observe v = portSpace.zero)
    (gs : List (Nat → Bool)) (hg : SpansCheap P S m gs) :
    ∃ extra : List (Nat → Bool), extra.length ≤ importCount S ops ∧
      ∀ v ∈ demands S outs m ops, InSpan portSpace (gs ++ extra) (P.observe v) := by
  induction ops generalizing m c gs with
  | nil =>
    refine ⟨[], by simp [importCount, sumList], ?_⟩
    intro v hv
    obtain ⟨a, hm, hget⟩ := List.mem_filterMap.mp hv
    have ha := of_decide_eq_true (List.mem_filter.mp hm).2
    simpa using hg a v ha.1 ha.2 hget
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => rw [hs] at hr; cases hr
    | some pair =>
      obtain ⟨m', c'⟩ := pair
      rw [hs] at hr
      obtain ⟨c0, hzero⟩ := stepInst_zero_of_some hs
      simp only [births, hzero, List.mem_append] at hb
      have hbirth : ∀ v, isMulInst i = true → instDst i ≤ S →
          memGet m' (instDst i) = some v → P.observe v = portSpace.zero := by
        intro v hm hc hv
        apply hb
        exact Or.inl (by simp [hm, hc, portValues, hv])
      let fresh := (portValues m (importPorts S i)).map P.observe
      obtain ⟨tail, hlen, htail⟩ :=
        ih hr (fun v hv => hb v (Or.inr hv)) (gs ++ fresh) (step_span P hs hbirth hg)
      refine ⟨fresh ++ tail, ?_, ?_⟩
      · have hf : fresh.length ≤ (importPorts S i).length := by
          simpa [fresh, portValues] using
            List.length_filterMap_le (memGet m) (importPorts S i)
        simp only [importCount, sumList_cons, List.length_append] at *
        omega
      · intro v hv
        simp only [demands, hzero, List.mem_append] at hv
        rcases hv with hh | ht
        · obtain ⟨s, hm, hget⟩ := List.mem_filterMap.mp hh
          obtain ⟨hsrc, hcheap⟩ := List.mem_filter.mp hm
          exact span_append _ (hg s v ((stepInst_srcs_pos hs).2 s hsrc).1
            (of_decide_eq_true hcheap) hget)
        · simpa only [List.append_assoc] using htail v ht

private def cutVectors (P : Projection) (S : Nat) (m : Mem) : List (Nat → Bool) :=
  (portValues m ((List.range S).map (· + 1))).map P.observe

/-- A window certifies independent observed obligations after killing all of
its cheap product writes. The observed basis can use combinations of reads. -/
def Certificate (S : Nat) (outs : List Nat) (m : Mem) (ops : List Inst) (k : Nat) : Prop :=
  ∃ P : Projection, (∀ v ∈ births S m ops, P.observe v = portSpace.zero) ∧
    ∃ basis : List (Nat → Bool), basis.length = k ∧
      (∀ u ∈ basis, InSpan portSpace ((demands S outs m ops).map P.observe) u) ∧
      ∀ i j, i < k → j < k → nthDef portSpace.zero basis i j = (i == j)

/-- Five independent observed obligations at capacity four require at least
one slow read into the cheap cells. Free ADD/SUB/COPY recomputation stays in
the span, and every cheap MUL recomputation is killed by the projection. -/
theorem window_budget {S k : Nat} {outs : List Nat} {ops : List Inst} {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf)) (cert : Certificate S outs m ops k) :
    k - S ≤ importCount S ops := by
  obtain ⟨P, hbirths, basis, hsize, hbasis, hdiagonal⟩ := cert
  have hstart : SpansCheap P S m (cutVectors P S m) := by
    intro a v ha hc hv
    apply inSpan_mem portSpace
    apply List.mem_map_of_mem
    apply List.mem_filterMap.mpr
    refine ⟨a, List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩, hv⟩
  have hcut : (cutVectors P S m).length ≤ S := by
    simpa [cutVectors, portValues] using
      List.length_filterMap_le (memGet m) ((List.range S).map (· + 1))
  obtain ⟨extra, hlen, hreads⟩ := scan P S outs ops hr hbirths _ hstart
  have hp := pivots_le_length portSpace (cutVectors P S m ++ extra) basis
    (fun j u => u j) (fun _ => rfl) (fun _ _ _ => rfl)
    (by simpa only [hsize] using hdiagonal)
    (fun u hu => inSpan_mono portSpace _ (fun _ hv => by
      obtain ⟨v, hmem, heq⟩ := List.mem_map.mp hv
      rw [← heq]
      exact hreads v hmem) (hbasis u hu))
  rw [List.length_append, hsize] at hp
  omega

/-- The windows are consecutive and use independent local projections. -/
def Partition (S : Nat) (outs : List Nat) (m : Mem) (c : Nat) : List (List Inst × Nat) → Prop
  | [] => True
  | (ops, k) :: rest =>
    Certificate S (if rest.isEmpty then outs else []) m ops k ∧
    ∃ m' c', runOps m c ops = some (m', c') ∧ Partition S outs m' c' rest

theorem partition_budget (S : Nat) (outs : List Nat) (blocks : List (List Inst × Nat))
    {m : Mem} {c : Nat} (cert : Partition S outs m c blocks) :
    sumList (fun b => b.2 - S) blocks ≤ importCount S (blocks.flatMap Prod.fst) := by
  induction blocks generalizing m c with
  | nil => simp [sumList, importCount]
  | cons b rest ih =>
    obtain ⟨hb, m', c', hr, ht⟩ := cert
    have hfirst := window_budget hr hb
    have htail := ih ht
    simp only [sumList_cons, List.flatMap_cons, importCount, sumList_append] at *
    omega

theorem program_budget (p : Program) (S : Nat) (blocks : List (List Inst × Nat))
    (hop : blocks.flatMap Prod.fst = p.ops)
    (cert : Partition S p.outputs (List.zip p.inputs (symbolicInputs 4)) 0 blocks) :
    sumList (fun b => b.2 - S) blocks ≤ importCount S p.ops := by
  rw [← hop]
  exact partition_budget S p.outputs blocks cert

/-- The budget counts only actual non-MUL reads above the chosen threshold. -/
theorem importCount_le_nonMul (S : Nat) (ops : List Inst) :
    importCount S ops ≤
      sumList (fun i => if isMulInst i then 0 else countGt S (instSrcs i)) ops := by
  apply sumList_le
  intro i _
  cases h : isMulInst i
  · by_cases hd : instDst i ≤ S
    · simp [importPorts, h, hd, filter_gt_len_eq_countGt]
    · simp [importPorts, h, hd]
  · simp [importPorts, h]

/-- Apply the obstruction to an interval of an arbitrary valid program. The
prefix determines the cut state, and the valid run supplies the window run. -/
theorem valid_window_budget {p : Program} (hv : ValidMatmul4x4 p)
    {pre ops post : List Inst} {outs : List Nat} (hsplit : p.ops = pre ++ (ops ++ post))
    {S k : Nat} {m : Mem} {c : Nat}
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m, c))
    (cert : Certificate S outs m ops k) :
    k - S ≤ importCount S ops := by
  obtain ⟨_, _, _, f, cf, hr, _⟩ := unpack_valid p hv
  rw [hsplit] at hr
  obtain ⟨m', c', hm, ht⟩ := runOps_append pre (ops ++ post) hr
  rw [hpre] at hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
  obtain ⟨mid, cmid, hwindow, _⟩ := runOps_append ops post ht
  exact window_budget hwindow cert

end Matmul4x4.Proofs.JointOperandWindows
