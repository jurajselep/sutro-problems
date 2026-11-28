import Matmul4x4.Proofs.GlobalEndpointBudget
import Matmul4x4.Proofs.StrictIncidence

namespace Matmul4x4.Proofs.ShortCycleProjection
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency

private theorem fin_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj,
      List.pairwise_map.mpr (ih.imp (fun hxy he => hxy (Fin.succ_inj.mp he)))⟩

private theorem parity_at {n : Nat} (a : Fin n) (w : Cube n) :
    parity (finList n) (fun i => (a == i) && w i) = w a := by
  have aux (xs : List (Fin n)) (nd : xs.Nodup) :
      parity xs (fun i => (a == i) && w i) = (decide (a ∈ xs) && w a) := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [parity_cons, ih (List.nodup_cons.mp nd).2]
      by_cases h : a = b
      · subst b
        simp [(List.nodup_cons.mp nd).1, bxor_false]
      · simp [h, beq_false_of_ne' h, false_bxor]
  simpa only [mem_finList, decide_true, Bool.true_and] using aux _ (fin_nodup n)

section
variable [DecidableEq LinVec]

/-- The contribution of a physical slot to the row at x applied to a vertex mark. -/
def slotBoundary (mark : LinVec → Bool) (x : LinVec) (r : Row) : Bool :=
  bxor (decide (r.u = x) && mark r.v) (decide (r.v = x) && mark r.u)

omit [DecidableEq LinVec] in
private theorem parity_left {α : Type} (xs : List α) (b : Bool) (f : α → Bool) :
    parity xs (fun x => b && f x) = (b && parity xs f) := by
  cases b <;> simp

private theorem edge_act (ks : List LinVec) (r : Row) (x : LinVec)
    (hx : x ∈ ks) (hu : r.u ∈ ks) (hv : r.v ∈ ks) (mark : LinVec → Bool) :
    act (edge ks r.u r.v) (fun j => mark (ks.get j)) (index ks x hx) =
      slotBoundary mark x r := by
  let w : Cube ks.length := fun j => mark (ks.get j)
  change parity (finList ks.length) (fun j =>
    bxor (position ks r.u (index ks x hx) && position ks r.v j)
      (position ks r.v (index ks x hx) && position ks r.u j) && w j) = _
  rw [position_index, position_index]
  simp only [bxor_and_distrib_right, parity_xor, Bool.and_assoc, parity_left]
  change (bxor
    ((decide (r.u = x)) && parity (finList ks.length) (fun j => (index ks r.v hv == j) && w j))
    ((decide (r.v = x)) && parity (finList ks.length) (fun j => (index ks r.u hu == j) && w j))) = _
  rw [parity_at, parity_at]
  have eu : ks.get (index ks r.u hu) = r.u := List.getElem_idxOf _
  have ev : ks.get (index ks r.v hv) = r.v := List.getElem_idxOf _
  simp only [w, eu, ev, slotBoundary]

/-- Read the action of the parity adjacency directly from selected slot occurrences.
    A repeated pair contributes once per occurrence, including when its orientation is reversed. -/
theorem slot_action (ks : List LinVec) (rs : List Row) (f : Fin 16)
    (cover : ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks)
    (mark : LinVec → Bool) (x : LinVec) (hx : x ∈ ks) :
    act (adjacency ks f rs) (fun j => mark (ks.get j)) (index ks x hx) =
      parity rs (fun r => charBit f r.tag && slotBoundary mark x r) := by
  induction rs with
  | nil => simp [act, adjacency]
  | cons r rs ih =>
    have tail := ih (fun s hs => cover s (List.Mem.tail _ hs))
    cases h : charBit f r.tag
    · simpa [adjacency, h, false_bxor] using tail
    · obtain ⟨hu,hv⟩ := cover r (List.Mem.head _) h
      simp only [adjacency,h,ite_true,parity_cons,Bool.true_and]
      change parity (finList ks.length) (fun j =>
        bxor (edge ks r.u r.v (index ks x hx) j) (adjacency ks f rs (index ks x hx) j)
          && mark (ks.get j)) = _
      simp only [bxor_and_distrib_right, parity_xor]
      change bxor (act (edge ks r.u r.v) _ _) (act (adjacency ks f rs) _ _) = _
      rw [edge_act ks r x hx hu hv mark, tail]

/-- A vertex mark with even selected-slot boundary is a kernel vector on the actual
    raw active cover. A lit marked vertex keeps the witness nonzero after restriction. -/
theorem kernel_from_slots (ks : List LinVec) (rs : List Row) (f : Fin 16)
    (nd : ks.Nodup) (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (mark : LinVec → Bool)
    (boundary : ∀ x ∈ active rs f ks,
      parity rs (fun r => charBit f r.tag && slotBoundary mark x r) = false)
    (x : LinVec) (hx : x ∈ active rs f ks) (lit : mark x = true) :
    let as := active rs f ks
    ∃ w : Cube as.length, w (index as x hx) = true ∧
      act (adjacency as f rs) w = fun _ => false := by
  let as := active rs f ks
  let w : Cube as.length := fun j => mark (as.get j)
  have e : as.get (index as x hx) = x := List.getElem_idxOf _
  refine ⟨w, ?_, ?_⟩
  · change mark (as.get (index as x hx)) = true
    rw [e,lit]
  have nd' : as.Nodup := by
    unfold as active
    rw [GlobalEndpointBudget.active_filter ks _ nd f]
    exact List.filter_sublist.nodup nd
  funext i
  let y := as.get i
  have hy : y ∈ as := List.get_mem ..
  have hi : index as y hy = i := Fin.ext (nd'.idxOf_getElem i i.isLt)
  rw [← hi, slot_action as rs f (active_cover rs f ks cover) mark y hy]
  exact boundary y hy

omit [DecidableEq LinVec] in
private theorem parity_perm {α : Type} {xs ys : List α} (f : α → Bool)
    (h : xs.Perm ys) : parity xs f = parity ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [parity_cons, parity_cons, ih]
  | swap x y zs => simp only [parity_cons, ← bxor_assoc, bxor_comm (f y) (f x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq LinVec] in
private theorem parity_append {α : Type} (xs ys : List α) (f : α → Bool) :
    parity (xs ++ ys) f = bxor (parity xs f) (parity ys f) := by
  induction xs with
  | nil => simp [false_bxor]
  | cons x xs ih => simp [ih, bxor_assoc]

/-- A local kernel certificate extends to the exact active adjacency whenever
    the remaining selected slots do not touch its marked directions. -/
theorem component_kernel (ks : List LinVec) (rs part rest : List Row) (f : Fin 16)
    (nd : ks.Nodup) (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (split : rs.Perm (part ++ rest)) (mark : LinVec → Bool)
    (localBoundary : ∀ x, parity part (fun r => charBit f r.tag && slotBoundary mark x r) = false)
    (outside : ∀ r ∈ rest, charBit f r.tag = true → mark r.u = false ∧ mark r.v = false)
    (r : Row) (hr : r ∈ part) (lit : charBit f r.tag = true) (marked : mark r.u = true) :
    let as := active rs f ks
    ∃ w : Cube as.length, w ≠ (fun _ => false) ∧
      act (adjacency as f rs) w = fun _ => false := by
  have hu := (active_cover rs f ks cover r (split.mem_iff.mpr (List.mem_append_left _ hr)) lit).1
  obtain ⟨w, hw, hz⟩ := kernel_from_slots ks rs f nd cover mark (fun x _ => by
    rw [parity_perm _ split, parity_append, localBoundary, false_bxor]
    calc
      _ = parity rest (fun _ => false) := by
        apply parity_congr
        intro r hr
        cases on : charBit f r.tag
        · simp
        · obtain ⟨hu,hv⟩ := outside r hr on
          simp [slotBoundary, hu, hv, false_bxor]
      _ = false := parity_false _) r.u hu marked
  exact ⟨w, fun e => Bool.false_ne_true ((congrFun e _).symm.trans hw), hz⟩

/-- A selector dark on every incident slot puts the direction in the inactive
    projection. The test uses raw activity even when selected slots can cancel. -/
theorem inactive_of_slot_dark (ks : List LinVec) (rs : List Row) (f : Fin 16)
    (nd : ks.Nodup) (x : LinVec)
    (dark : ∀ r ∈ rs, r.u = x ∨ r.v = x → charBit f r.tag = false) :
    x ∉ active rs f ks := by
  rw [active, GlobalEndpointBudget.active_filter ks _ nd]
  intro hx
  obtain ⟨t, ht, hOn⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
  unfold GlobalEndpointBudget.star at ht
  obtain ⟨o, ho, hot⟩ := List.mem_map.mp ht
  obtain ⟨ho, eq⟩ := List.mem_filter.mp ho
  have eq' : o.1 = x := beq_iff_eq.mp eq
  rcases List.mem_append.mp ho with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have no := dark r hr (Or.inl eq')
    rw [← hot, no] at hOn
    contradiction
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have no := dark r hr (Or.inr eq')
    rw [← hot, no] at hOn
    contradiction

omit [DecidableEq LinVec] in
/-- The original saturated count pairs already contradict the strict incidence theorem. -/
theorem old_pairs_excluded (p : Program) (hv : ValidMatmul4x4 p) (ks : List LinVec)
    (cover : ∀ w ∈ FourUse.collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, w.1 ∈ ks ∧ w.2 ∈ ks) :
    let P := (FourUse.collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length
    ¬ ((P = 35 ∧ ks.length = 50) ∨ (P = 36 ∧ ks.length = 48)) := by
  obtain ⟨_, _, _, m, c, hr, hc⟩ := TierDecomp.unpack_valid p hv
  dsimp
  intro pairs
  let ws := FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  change (ws.length = 35 ∧ ks.length = 50) ∨ (ws.length = 36 ∧ ks.length = 48) at pairs
  have more : ws.length < ks.length := by rcases pairs with h | h <;> omega
  have bound := StrictIncidence.strict_cover ws ks (ExactProducts.spans_outputs p hr hc) cover more
  rcases pairs with h | h <;> omega


end

/-- The number of even-edge selected runs when the scan starts just after a dark edge. -/
private def evenRunCount : List Bool → Nat → Nat
  | [], run => if 0 < run ∧ run % 2 = 0 then 1 else 0
  | true :: rest, run => evenRunCount rest (run + 1)
  | false :: rest, run => evenRunCount rest 0 + (if 0 < run ∧ run % 2 = 0 then 1 else 0)

/-- Nullity of a cyclic selection on its raw active vertices. The all-selected
    cycle has one free bit in odd order and two in even order. -/
def cycleNullity (bits : List Bool) : Nat :=
  let trail := bits.dropWhile id
  if trail.isEmpty then
    if bits.length % 2 = 0 then 2 else 1
  else
    evenRunCount (trail ++ bits.takeWhile id) 0

private def selection (word : List Nat) (f : Nat) : List Bool :=
  word.map (fun t => charBit (Fin.ofNat 16 f) (Fin.ofNat 16 t))

private def characters := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 1, 2, 4, 8]

def totalCycleNullity (word : List Nat) : Nat :=
  (characters.map (fun f => cycleNullity (selection word f))).sum

def hasDark (word : List Nat) : Bool :=
  characters.any (fun f => (selection word f).all (!·))

/-- Enumerate words in first-independent-tag basis order.  The next tag is either in
    the current span, encoded by [1, width), or adds the next basis bit at width. -/
def normalizedWords : Nat → Nat → List Nat → List (List Nat)
  | 0, _, rev => if rev.head? == rev.getLast? then [] else [rev.reverse]
  | n+1, width, rev =>
    (List.range' 1 (if width < 16 then width else 15)).flatMap fun t =>
      if rev.head? == some t then [] else
        normalizedWords n (if t == width then 2 * width else width) (t :: rev)

private def spendsMore (word : List Nat) : List Nat → Nat → Bool
  | [], _ => false
  | f :: fs, left =>
    let cost := cycleNullity (selection word f)
    cost > left || spendsMore word fs (left - cost)

private def checkWords (n : Nat) (test : List Nat → Bool) : Bool :=
  (normalizedWords (n-2) 4 [2,1]).all (fun w => test w || spendsMore w characters 2)

private def normalizedDark (word : List Nat) : Bool :=
  !(word.contains 8)


set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem short_cycle_census :
    checkWords 3 (fun _ => false) = true ∧
    checkWords 4 normalizedDark = true ∧
    checkWords 5 (fun _ => false) = true ∧
    checkWords 6 (fun w => normalizedDark w || spendsMore w characters 1) = true ∧
    checkWords 7 normalizedDark = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The spectral rank-eight compression on any inactive-coordinate projection
    rules out a dark defect-two cycle. One positive odd cycle costs seven vertices. -/
theorem no_dark_double (defect ones twos : Nat)
    (inventory : defect = ones + 2 * twos) (odd : defect % 2 = 1)
    (vertices : 7 * ones + 4 * twos ≤ 21)
    (projection : 5 + 2 * 2 ≤ defect) : False := by omega

/-- After excluding dark defect-two cycles, the only way to reach defect five
    on 21 cycle vertices is the exceptional hexagon plus cycles of orders seven and eight. -/
theorem residual_inventory (ones hexagons longTwos defect : Nat)
    (odd : defect % 2 = 1) (minimum : 5 ≤ defect)
    (inventory : defect = ones + 2 * hexagons + 2 * longTwos)
    (vertices : 7 * ones + 6 * hexagons + 8 * longTwos ≤ 21)
    (exception : hexagons ≤ 1) :
    ones = 1 ∧ hexagons = 1 ∧ longTwos = 1 ∧ defect = 5 ∧
      7 * ones + 6 * hexagons + 8 * longTwos = 21 := by omega

theorem dark_seven_contradiction (defect : Nat) (eq : defect = 5)
    (projection : 5 + 2 * 1 ≤ defect) : False := by omega

end Matmul4x4.Proofs.ShortCycleProjection
