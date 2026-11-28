import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.OccurrenceCut

open Spec Pigeonhole TierDecomp CutwidthM1 DependencyPaths FourUse SpaceTime

abbrev Signal := Nat → Bool
abbrev WireMap := Nat → Signal

/-- Multiplication is a new source for quadratic transport. A seed may
    be zero, carry an occurrence label, or carry the actual product. -/
def writeSignal (i : Inst) (w : WireMap) (seed : Signal) : Signal :=
  match i with
  | .mul _ _ _ => seed
  | .copy _ a => w a
  | .add _ a b | .sub _ a b => portSpace.add (w a) (w b)

def writeWire (i : Inst) (w : WireMap) (seed : Signal) : WireMap :=
  fun a => if a = instDst i then writeSignal i w seed else w a

/-- A suffix experiment reads multiplication operands before the write.
    The exit observations are in output order. -/
def observations (seed : Nat → Signal) (outs : List Nat) :
    Nat → List Inst → WireMap → List Signal
  | _, [], w => outs.map w
  | k, i :: rest, w =>
      (if isMulInst i then (instSrcs i).map w else []) ++
        observations seed outs (k + 1) rest (writeWire i w (seed k))

theorem observations_span (seed : Nat → Signal) (outs : List Nat)
    (gs : List Signal) (k : Nat) (ops : List Inst) (w : WireMap)
    (hseed : ∀ j, k ≤ j → InSpan portSpace gs (seed j))
    (hcut : ∀ a ∈ liveAt ops outs, InSpan portSpace gs (w a)) :
    ∀ v ∈ observations seed outs k ops w, InSpan portSpace gs v := by
  induction ops generalizing k w with
  | nil =>
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact hcut a (mem_liveAt_nil ha)
  | cons i rest ih =>
    have hs : ∀ a ∈ instSrcs i, InSpan portSpace gs (w a) :=
      fun a ha => hcut a (mem_liveAt_of_src rest outs ha)
    intro v hv
    rw [observations, List.mem_append] at hv
    rcases hv with hi | ht
    · split at hi
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact hs a ha
      · simp at hi
    · apply ih (k + 1) (writeWire i w (seed k)) (fun j hj => hseed j (by omega)) _ v ht
      intro a ha
      by_cases eq : a = instDst i
      · simp only [writeWire, eq]
        cases i with
        | mul => exact hseed k (Nat.le_refl k)
        | copy d b => exact hs b (by simp [instSrcs])
        | add d b c | sub d b c =>
          exact inSpan_add portSpace gs (hs b (by simp [instSrcs])) (hs c (by simp [instSrcs]))
      · simpa only [writeWire, ite_eq_right eq] using hcut a (mem_liveAt_of_ne_dst rest outs ha eq)

/-- With zero perturbation seeds at all suffix products, any identity
    minor obtained by row operations on the observations fits through
    the physical live addresses. -/
theorem live_of_transfer_minor (ops : List Inst) (outs : List Nat) (w : WireMap)
    (ws : List Signal)
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hw : ∀ v ∈ ws, InSpan portSpace (observations (fun _ => portSpace.zero) outs 0 ops w) v) :
    ws.length ≤ (liveTau ops outs).length := by
  let gs := (liveTau ops outs).map w
  have hobs := observations_span (fun _ => portSpace.zero) outs gs 0 ops w
    (fun _ _ => inSpan_zero portSpace gs) (by
      intro a ha
      exact inSpan_mem portSpace gs (List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr ha, rfl⟩))
  have h := pivots_le_length portSpace gs ws (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) hp
    (fun v hv => inSpan_mono portSpace _ hobs (hw v hv))
  simpa only [gs, List.length_map] using h

theorem above_of_transfer_minor (p : Program) (ops : List Inst) (S : Nat) (w : WireMap)
    (ws : List Signal) (hout : ∀ a ∈ p.outputs, a ≥ 1)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f, cf))
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hw : ∀ v ∈ ws,
      InSpan portSpace (observations (fun _ => portSpace.zero) p.outputs 0 ops w) v) :
    ws.length ≤ S + countGt S (allSrcs ops) + exitReadsAbove S p := by
  have h := live_of_transfer_minor ops p.outputs w ws hp hw
  have reads := suffix_exit_reads_ge S p ops hr hout
  omega

/-- The actual projected poststate agrees with the wire update when the
    seed of this occurrence is the actual product. This uses the original
    read-before-write semantics, including in-place copies and products. -/
theorem step_commutes (project : Poly → Signal)
    (hadd : ∀ a b, project (polyAdd a b) = portSpace.add (project a) (project b))
    (hsub : ∀ a b, project (polySub a b) = portSpace.add (project a) (project b))
    {i : Inst} {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next, nc)) :
    writeWire i (fun a => project ((memGet m a).getD []))
      (project ((memGet next (instDst i)).getD [])) =
    fun a => project ((memGet next a).getD []) := by
  funext a
  by_cases eq : a = instDst i
  · subst a
    simp only [writeWire, ite_true]
    cases i with
    | mul => rfl
    | copy d b =>
      obtain ⟨v, hv, rfl⟩ := stepInst_copy_inv hs
      simp [writeSignal, instDst, hv, memGet_memSet_eq]
    | add d b e =>
      obtain ⟨x, y, hx, hy, rfl⟩ := stepInst_add_inv hs
      simp [writeSignal, instDst, hx, hy, memGet_memSet_eq, hadd]
    | sub d b e =>
      obtain ⟨x, y, hx, hy, rfl⟩ := stepInst_sub_inv hs
      simp [writeSignal, instDst, hx, hy, memGet_memSet_eq, hsub]
  · simp only [writeWire, ite_eq_right eq, stepInst_other_eq hs eq]

/-- A certificate can specialize its initial perturbations to the expensive
    side. Row elimination may be used before exhibiting the identity minor. -/
theorem high_live_of_transfer_minor (ops : List Inst) (outs : List Nat)
    (S : Nat) (w : WireMap) (ws : List Signal)
    (hcheap : ∀ a ≤ S, w a = portSpace.zero)
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hw : ∀ v ∈ ws, InSpan portSpace (observations (fun _ => portSpace.zero) outs 0 ops w) v) :
    ws.length ≤ ((liveTau ops outs).filter (fun a => decide (S < a))).length := by
  let high := (liveTau ops outs).filter (fun a => decide (S < a))
  let gs := high.map w
  have hobs := observations_span (fun _ => portSpace.zero) outs gs 0 ops w
    (fun _ _ => inSpan_zero portSpace gs) (by
      intro a ha
      by_cases h : S < a
      · apply inSpan_mem portSpace gs
        refine List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨?_, by simp [h]⟩, rfl⟩
        exact (mem_dedupNat _).mpr ha
      · rw [hcheap a (by omega)]
        exact inSpan_zero portSpace gs)
  have h := pivots_le_length portSpace gs ws (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) hp
    (fun v hv => inSpan_mono portSpace _ hobs (hw v hv))
  simpa only [gs, List.length_map] using h

private theorem filter_gt_len (S : Nat) (as : List Nat) :
    (as.filter (fun a => decide (S < a))).length = countGt S as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : S < a <;> simp [countGt, sumList, h, b2n] at ih ⊢ <;> omega

theorem above_of_high_transfer_minor (p : Program) (ops : List Inst)
    (S : Nat) (w : WireMap) (ws : List Signal)
    (hcheap : ∀ a ≤ S, w a = portSpace.zero)
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hw : ∀ v ∈ ws,
      InSpan portSpace (observations (fun _ => portSpace.zero) p.outputs 0 ops w) v) :
    ws.length ≤ countGt S (allSrcs ops) + exitReadsAbove S p := by
  let srcs := allSrcs ops ++ p.outputs
  let high := (liveTau ops p.outputs).filter (fun a => decide (S < a))
  let sources := (dedupNat srcs).filter (fun a => decide (S < a))
  have inclusion : ∀ a ∈ high, a ∈ sources := by
    intro a ha
    obtain ⟨ha, hg⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨(mem_dedupNat srcs).mpr
      (liveAt_sub_allSrcs_append_outs ops p.outputs ((mem_dedupNat _).mp ha)), hg⟩
  have h := high_live_of_transfer_minor ops p.outputs S w ws hcheap hp hw
  have hs := noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat (liveAt ops p.outputs))) inclusion
  have hr := countGt_dedupNat_le S srcs
  have he : sources.length = countGt S (dedupNat srcs) := filter_gt_len _ _
  rw [← he, countGt_append] at hr
  exact Nat.le_trans h (Nat.le_trans hs hr)

/-- Word-packed replay for executable minor certificates. Every bit uses
    the same physical instruction and exit order as the abstract replay. -/
def packedWrite (i : Inst) (w : Nat → Nat) : Nat → Nat :=
  fun a => if a = instDst i then
    match i with
    | .mul _ _ _ => 0
    | .copy _ b => w b
    | .add _ b c | .sub _ b c => w b ^^^ w c
  else w a

def packedObservations (outs : List Nat) : List Inst → (Nat → Nat) → List Nat
  | [], w => outs.map w
  | i :: rest, w =>
    (if isMulInst i then (instSrcs i).map w else []) ++
      packedObservations outs rest (packedWrite i w)

private theorem packedWrite_bits (i : Inst) (w : Nat → Nat) :
    (fun a => (packedWrite i w a).testBit) =
    writeWire i (fun a => (w a).testBit) portSpace.zero := by
  funext a j
  by_cases h : a = instDst i
  · cases i <;> simp [packedWrite, writeWire, writeSignal, h, portSpace, Nat.testBit_xor]
    all_goals
      rename_i d b c
      cases (w b).testBit j <;> cases (w c).testBit j <;> rfl
  · simp [packedWrite, writeWire, h]

theorem packedObservations_bits (outs : List Nat) (ops : List Inst) (w : Nat → Nat) (k : Nat) :
    (packedObservations outs ops w).map Nat.testBit =
    observations (fun _ => portSpace.zero) outs k ops (fun a => (w a).testBit) := by
  induction ops generalizing k w with
  | nil => simp [packedObservations, observations, List.map_map, Function.comp_def]
  | cons i rest ih =>
    simp only [packedObservations, observations, List.map_append]
    rw [ih (packedWrite i w) (k + 1), packedWrite_bits]
    cases isMulInst i <;> simp [List.map_map, Function.comp_def]

/-- A right inverse on selected observations turns a full-rank transfer
    minor into a list of distinct unit words. -/
theorem live_of_packed_units (outs : List Nat) (ops : List Inst) (w : Nat → Nat) (n : Nat)
    (hu : ∀ i : Fin n, 2 ^ i.val ∈ packedObservations outs ops w) :
    n ≤ (liveTau ops outs).length := by
  let unit := fun (i : Fin n) (j : Nat) => i.val == j
  let ws := (finList n).map unit
  have hlen : ws.length = n := by simp [ws, length_finList]
  have res := live_of_transfer_minor ops outs (fun a => (w a).testBit) ws (by
    intro i j hi _
    rw [hlen] at hi
    rw [show nthDef portSpace.zero ws i = unit ⟨i, hi⟩ from
      nthDef_finList_map portSpace.zero unit ⟨i, hi⟩]) (by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    apply inSpan_mem
    rw [← packedObservations_bits]
    refine List.mem_map.mpr ⟨2 ^ i.val, hu i, ?_⟩
    funext j
    rw [Nat.testBit_two_pow]
    change decide (i.val = j) = (i.val == j)
    by_cases h : i.val = j
    · simp [h]
    · simp [h])
  simpa only [hlen] using res

end Matmul4x4.Proofs.OccurrenceCut
