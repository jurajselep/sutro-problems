import Matmul4x4.Proofs.ExactProducts
import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.ParitySupport

open Matmul4x4.Spec Algebra Pigeonhole SpaceTime FourUse TierDecomp

abbrev Coeff := Fin 4 → Fin 4 → Bool

structure Tagged where
  u : LinVec
  v : LinVec
  tag : Coeff

def expand (select : Coeff → Bool) (rows : List Tagged) : QuadForm :=
  rows.foldr (fun row acc => qAdd (qScale (select row.tag) (wedge row.u row.v)) acc) qZero

private def bit (n : Nat) : Bool := n % 2 == 1

private def tagRows : List (LinVec × LinVec) → (Fin 4 → Fin 4 → Nat) → List Tagged
  | [], _ => []
  | (u,v)::rest, masks =>
    ⟨u, v, fun i j => bit (masks i j)⟩ :: tagRows rest (fun i j => masks i j / 2)

private theorem tagRows_map (ws : List (LinVec × LinVec)) (masks : Fin 4 → Fin 4 → Nat) :
    (tagRows ws masks).map (fun r => (r.u,r.v)) = ws := by
  induction ws generalizing masks with
  | nil => rfl
  | cons w rest ih => obtain ⟨u,v⟩ := w; simp [tagRows, ih]

private theorem expand_coordinate (ws : List (LinVec × LinVec))
    (masks : Fin 4 → Fin 4 → Nat) (i j : Fin 4) :
    expand (fun t => t i j) (tagRows ws masks) =
      comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) (masks i j) := by
  induction ws generalizing masks with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨u,v⟩ := w
    change qAdd (qScale (bit (masks i j)) (wedge u v))
      (expand (fun t => t i j) (tagRows rest (fun i j => masks i j / 2))) = _
    rw [ih]
    simp only [List.map_cons, comb]
    change _ = if bit (masks i j) then qAdd (wedge u v) _ else _
    cases bit (masks i j) <;> funext a b <;> simp [qAdd, qScale, false_bxor]

/-- One system of tags gives all sixteen binary output expansions on the ordered exact list. -/
theorem exact_tags (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    ∃ rows : List Tagged,
      rows.map (fun r => (r.u,r.v)) =
        collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ i j : Fin 4, expand (fun t => t i j) rows = cOut i j := by
  classical
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  let masks (i j : Fin 4) := Classical.choose (ExactProducts.spans_outputs p hr hc i j)
  exact ⟨tagRows ws masks, tagRows_map ws masks, fun i j =>
    (expand_coordinate ws masks i j).trans
      (Classical.choose_spec (ExactProducts.spans_outputs p hr hc i j)).2⟩

private theorem expand_zero (rows : List Tagged) : expand (fun _ => false) rows = qZero := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    change qAdd (qScale false (wedge r.u r.v)) (expand (fun _ => false) rest) = qZero
    rw [ih]
    funext a b; rfl

private theorem expand_xor (left right : Coeff → Bool) (rows : List Tagged) :
    expand (fun t => bxor (left t) (right t)) rows =
      qAdd (expand left rows) (expand right rows) := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    change qAdd (qScale (bxor (left r.tag) (right r.tag)) (wedge r.u r.v))
        (expand (fun t => bxor (left t) (right t)) rest) = _
    rw [ih]
    funext a b
    change bxor (bxor (left r.tag) (right r.tag) && wedge r.u r.v a b)
        (bxor (expand left rest a b) (expand right rest a b)) =
      bxor (bxor (left r.tag && wedge r.u r.v a b) (expand left rest a b))
        (bxor (right r.tag && wedge r.u r.v a b) (expand right rest a b))
    cases left r.tag <;> cases right r.tag <;> cases wedge r.u r.v a b <;>
      cases (expand left rest a b) <;> cases (expand right rest a b) <;>
      rfl

private def entry (idx : Fin 16) (t : Coeff) : Bool :=
  t ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

/-- Dot product of a coefficient matrix with a full product tag. -/
def selected (coef tag : Coeff) : Bool :=
  (finList 16).foldr (fun idx acc => bxor (entry idx coef && entry idx tag) acc) false

/-- The same ordered tags work for every binary linear combination of outputs. -/
theorem exact_combination (rows : List Tagged) (coef : Coeff)
    (h : ∀ i j, expand (fun t => t i j) rows = cOut i j) :
    expand (selected coef) rows = omegaMat4 coef := by
  unfold selected omegaMat4
  generalize finList 16 = indices
  induction indices with
  | nil => exact expand_zero rows
  | cons idx rest ih =>
    simp only [List.foldr_cons]
    rw [expand_xor, ih]
    congr 1
    change expand (fun t => entry idx coef && entry idx t) rows =
      qScale (entry idx coef)
        (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
    cases he : entry idx coef
    · simp only [Bool.false_and, expand_zero]
      funext a b; rfl
    · simp only [Bool.true_and, entry, h]
      funext a b; rfl

private theorem wedge_swap (u v : LinVec) : wedge v u = wedge u v := by
  funext a b
  simp only [wedge]
  rw [Bool.and_comm (v a), Bool.and_comm (v b), bxor_comm]

theorem zero_left (v : LinVec) : wedge vZero v = qZero := by
  funext a b; rfl

theorem zero_right (u : LinVec) : wedge u vZero = qZero := by
  rw [wedge_swap, zero_left]

def samePair (u v : LinVec) (r : Tagged) : Prop :=
  (r.u = u ∧ r.v = v) ∨ (r.u = v ∧ r.v = u)

noncomputable def matchesBit (u v : LinVec) (r : Tagged) : Bool :=
  @decide _ (Classical.propDecidable (samePair u v r))

noncomputable def pairCount (select : Coeff → Bool) (u v : LinVec) (rows : List Tagged) : Nat :=
  (rows.filter (fun r => matchesBit u v r && select r.tag)).length

/-- Collapse one unordered operand pair. Counts refer to physical list positions. -/
theorem split_pair (select : Coeff → Bool) (u v : LinVec) (rows : List Tagged) :
    expand select rows =
      qAdd (qScale (bit (pairCount select u v rows)) (wedge u v))
        (expand select (rows.filter (fun r => !matchesBit u v r))) := by
  classical
  induction rows with
  | nil => funext a b; rfl
  | cons r rest ih =>
    have swap := wedge_swap u v
    cases hmatch : matchesBit u v r
    · funext a b
      have pt := congrFun (congrFun ih a) b
      simp only [pairCount, List.filter_cons, hmatch, Bool.false_and,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, expand, List.foldr_cons] at pt ⊢
      simp only [qAdd, qScale] at pt ⊢
      rw [pt]
      exact bxor_left_comm _ _ _
    · have hm : samePair u v r := by simpa [matchesBit] using hmatch
      have hw : wedge r.u r.v = wedge u v := by
        rcases hm with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rw [hu,hv]
        exact swap
      cases hs : select r.tag
      · simp only [pairCount, List.filter_cons, hmatch, hs, Bool.and_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, expand, List.foldr_cons]
        funext a b
        simpa [pairCount, expand, qScale, qAdd, false_bxor] using congrFun (congrFun ih a) b
      · have hflip (n : Nat) : bit (n+1) = !bit n := by
          unfold bit
          have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hn with h | h
          · have hh : (n+1) % 2 = 1 := by omega
            simp [h, hh]
          · have hh : (n+1) % 2 = 0 := by omega
            simp [h, hh]
        funext a b
        have pt := congrFun (congrFun ih a) b
        simp only [pairCount, List.filter_cons, hmatch, hs, Bool.and_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, expand,
          List.foldr_cons, hflip, hw, qScale, qAdd, Bool.true_and] at pt ⊢
        rw [pt]
        generalize bit ((rest.filter fun r => matchesBit u v r && select r.tag).length) = k
        generalize wedge u v a b = w
        cases k <;> cases w <;> simp [← bxor_assoc, bxor_self, false_bxor]

private def packRestricted (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

/-- Restriction to the four companion-pencil basis matrices, on the same full tag. -/
def restrictedTag (t : Coeff) : Fin 16 :=
  packRestricted (selected idMat4 t) (selected compP1 t)
    (selected compP2 t) (selected compP3 t)

private theorem selected_xor_left (a b t : Coeff) :
    selected (fun i j => bxor (a i j) (b i j)) t =
      bxor (selected a t) (selected b t) := by
  unfold selected
  generalize finList 16 = indices
  induction indices with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldr_cons, ih]
    change bxor (bxor (entry k a) (entry k b) && entry k t) _ = _
    generalize (List.foldr (fun idx acc => bxor (entry idx a && entry idx t) acc) false rest) = x
    generalize (List.foldr (fun idx acc => bxor (entry idx b && entry idx t) acc) false rest) = y
    cases entry k t <;> cases entry k a <;> cases entry k b <;> cases x <;> cases y <;> rfl

private theorem selected_gate_left (b : Bool) (a t : Coeff) :
    selected (fun i j => b && a i j) t = (b && selected a t) := by
  cases b
  · unfold selected
    generalize finList 16 = indices
    induction indices with
    | nil => rfl
    | cons k rest ih => simpa [entry, false_bxor] using ih
  · rfl

private theorem charBit_packRestricted (f : Fin 16) (a b c d : Bool) :
    CharacterRows.charBit f (packRestricted a b c d) =
      bxor (bxor ((f.val / 1 % 2 == 1) && a) ((f.val / 2 % 2 == 1) && b))
        (bxor ((f.val / 4 % 2 == 1) && c) ((f.val / 8 % 2 == 1) && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem selected_pencil (f : Fin 16) (t : Coeff) :
    selected (f16Mat f) t = CharacterRows.charBit f (restrictedTag t) := by
  unfold f16Mat restrictedTag
  rw [selected_xor_left, selected_xor_left, selected_xor_left, charBit_packRestricted]
  simp only [selected_gate_left, Nat.div_one]

/-- The binary pencil acts on the very slots whose full tags give the sixteen outputs. -/
theorem pencil_expansion (rows : List Tagged)
    (h : ∀ i j, expand (fun t => t i j) rows = cOut i j) (f : Fin 16) :
    expand (fun t => CharacterRows.charBit f (restrictedTag t)) rows = omegaMat4 (f16Mat f) := by
  rw [← funext (selected_pencil f)]
  exact exact_combination rows (f16Mat f) h

theorem expand_append (select : Coeff → Bool) (a b : List Tagged) :
    expand select (a ++ b) = qAdd (expand select a) (expand select b) := by
  induction a with
  | nil => funext i j; simp [expand, qAdd, qZero, false_bxor]
  | cons r rs ih =>
    change qAdd _ (expand select (rs ++ b)) = qAdd (qAdd _ (expand select rs)) _
    rw [ih]
    funext i j
    simp only [qAdd, bxor_assoc]

/-- Partition physical slots by a component predicate, preserving each occurrence. -/
theorem expand_partition (select : Coeff → Bool) (inComponent : Tagged → Bool)
    (rows : List Tagged) :
    expand select rows =
      qAdd (expand select (rows.filter inComponent))
        (expand select (rows.filter fun r => !inComponent r)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    funext i j
    have hh := congrFun (congrFun ih i) j
    cases hp : inComponent r <;>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, expand, List.foldr_cons, qAdd] at hh ⊢
    · rw [hh]; exact bxor_left_comm _ _ _
    · rw [hh]; exact (bxor_assoc _ _ _).symm

/-- Deleting slots outside a physical component leaves all of its pair entries unchanged. -/
theorem pairCount_filter (select : Coeff → Bool) (inComponent : Tagged → Bool)
    (u v : LinVec) (rows : List Tagged)
    (h : ∀ r ∈ rows, samePair u v r → inComponent r = true) :
    pairCount select u v (rows.filter inComponent) = pairCount select u v rows := by
  classical
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    by_cases hm : samePair u v r
    · have hp := h r (by simp) hm
      cases hs : select r.tag <;> simp [pairCount, hp, matchesBit, hm, hs] at ht ⊢
      all_goals omega
    · cases hp : inComponent r <;>
        simpa [pairCount, List.filter_cons, hp, matchesBit, hm] using ht

/-- Both slots can be physically selected even though their adjacency entry vanishes. -/
theorem parallel_selected_cancel (select : Coeff → Bool) (u v : LinVec) (a b : Tagged)
    (ha : samePair u v a) (hb : samePair u v b)
    (hsa : select a.tag = true) (hsb : select b.tag = true) :
    expand select [a,b] = qZero := by
  rw [split_pair select u v]
  simp [pairCount, matchesBit, ha, hb, hsa, hsb, bit]
  funext i j
  rfl

/-- Exact pencil and coordinate identities obtained from one set of physical product slots. -/
theorem exact_pencil_tags (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    ∃ rows : List Tagged,
      rows.map (fun r => (r.u,r.v)) =
        collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ i j, expand (fun t => t i j) rows = cOut i j) ∧
      ∀ f, expand (fun t => CharacterRows.charBit f (restrictedTag t)) rows =
        omegaMat4 (f16Mat f) := by
  obtain ⟨rows, hrows, htag⟩ := exact_tags p hr hc
  exact ⟨rows, hrows, htag, pencil_expansion rows htag⟩

private theorem exact_wedges_nonzero (ops : List Inst) (m : Mem) (out : List Nat)
    (hvd : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∀ w ∈ collectEssMulWedgesExact m ops out, wedge w.1 w.2 ≠ qZero := by
  classical
  induction ops generalizing m with
  | nil => simp [collectEssMulWedgesExact]
  | cons inst rest ih =>
    cases hs : stepInst m 0 inst with
    | none => simp [collectEssMulWedgesExact, hs]
    | some mc =>
      obtain ⟨m', c⟩ := mc
      have ht := ih m' (stepInst_preserves_validDeg hvd hs)
      cases inst with
      | copy | add | sub => simpa [collectEssMulWedgesExact, hs] using ht
      | mul dst s1 s2 =>
        obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem⟩ := stepInst_mul_inv hs
        have hmd : memGet m' dst = some prod := by
          rw [hmem]
          exact memGet_memSet_eq _ _ _
        obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
        simp only [collectEssMulWedgesExact, hs, hm1, hm2, hmd]
        split
        · rename_i h
          intro w hw
          rcases List.mem_cons.mp hw with he | he
          · subst w
            exact fun hz => (of_decide_eq_true h).2 (hqw.trans hz)
          · exact ht _ he
        · exact ht

/-- Physical exact slots have two distinct nonzero direction endpoints. -/
theorem exact_endpoints (p : Program) (rows : List Tagged)
    (hrows : rows.map (fun r => (r.u,r.v)) =
      collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs) :
    ∀ r ∈ rows, r.u ≠ r.v ∧ r.u ≠ vZero ∧ r.v ≠ vZero := by
  intro r hr
  have hn := exact_wedges_nonzero p.ops _ p.outputs
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
    (r.u,r.v) (hrows ▸ List.mem_map_of_mem hr)
  exact ⟨fun he => hn (by simp [he, wedge_self]),
    fun he => hn (by simp [he, zero_left]), fun he => hn (by simp [he, zero_right])⟩

/-- The restricted tag of an unordered operand pair is the XOR over all its physical slots. -/
noncomputable def pairTag (u v : LinVec) (rows : List Tagged) : Fin 16 :=
  rows.foldr (fun r acc => if matchesBit u v r then (restrictedTag r.tag).xor acc else acc) 0

open CharacterRows (charBit)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem charBit_xor_checked :
    (finList 16).all (fun f => (finList 16).all (fun a => (finList 16).all (fun b =>
      charBit f (a.xor b) == bxor (charBit f a) (charBit f b)))) = true := by decide

theorem charBit_xor (f a b : Fin 16) :
    charBit f (a.xor b) = bxor (charBit f a) (charBit f b) :=
  eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ charBit_xor_checked f) a) b)

theorem charBit_zero (f : Fin 16) : charBit f 0 = false := by
  have h : (finList 16).all (fun f => !charBit f 0) = true := by decide
  simpa using forall_fin_of_all _ h f

/-- The collapsed binary adjacency entry is the parity of the selected slot count. -/
theorem pairTag_character (f : Fin 16) (u v : LinVec) (rows : List Tagged) :
    charBit f (pairTag u v rows) =
      bit (pairCount (fun t => charBit f (restrictedTag t)) u v rows) := by
  induction rows with
  | nil => exact charBit_zero f
  | cons r rs ih =>
    cases hp : matchesBit u v r
    · simpa [pairTag, pairCount, hp] using ih
    · have hflip (n : Nat) : bit (n+1) = !bit n := by
        unfold bit
        by_cases h : n % 2 = 0
        · have hn : (n+1) % 2 = 1 := by omega
          simp [h, hn]
        · have hn : n % 2 = 1 := by omega
          have hn' : (n+1) % 2 = 0 := by omega
          simp [hn, hn']
      change charBit f (if matchesBit u v r then (restrictedTag r.tag).xor (pairTag u v rs)
        else pairTag u v rs) = _
      rw [hp, ite_eq_left rfl, charBit_xor, ih]
      cases hb : charBit f (restrictedTag r.tag) <;>
        simp [pairCount, hp, hb, hflip, false_bxor]
      cases bit ((rs.filter (fun r => matchesBit u v r && charBit f (restrictedTag r.tag))).length) <;> rfl

/-- The actual tensor contribution of an unordered pair uses its aggregated tag. -/
theorem split_pencil_pair (f : Fin 16) (u v : LinVec) (rows : List Tagged) :
    expand (fun t => charBit f (restrictedTag t)) rows =
      qAdd (qScale (charBit f (pairTag u v rows)) (wedge u v))
        (expand (fun t => charBit f (restrictedTag t))
          (rows.filter fun r => !matchesBit u v r)) := by
  rw [pairTag_character]
  exact split_pair _ _ _ _

def nonzeroCharacters : List (Fin 16) :=
  (finList 16).filter fun f => f != 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem simultaneous_character_count (a b : Fin 16) (ha : a ≠ 0) (hb : b ≠ 0) :
    4 ≤ (nonzeroCharacters.filter fun f => charBit f a && charBit f b).length := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
      (a == 0 || b == 0) ||
        decide (4 ≤ (nonzeroCharacters.filter fun f => charBit f a && charBit f b).length))) = true := by decide
  have hf := forall_fin_of_all _ (forall_fin_of_all _ h a) b
  simpa [ha, hb] using hf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem two_tag_support_bound (a b : Fin 16) :
    (nonzeroCharacters.filter fun f => charBit f a || charBit f b).length ≤ 12 := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide ((nonzeroCharacters.filter fun f => charBit f a || charBit f b).length ≤ 12))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h a) b)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem cycle4_paired_character_count (a b : Fin 16) :
    3 ≤ (nonzeroCharacters.filter fun f => !charBit f a && !charBit f b).length := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (3 ≤ (nonzeroCharacters.filter fun f => !charBit f a && !charBit f b).length))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h a) b)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem cycle6_paired_character_count (a b c : Fin 16) :
    1 ≤ (nonzeroCharacters.filter fun f => !charBit f a && !charBit f b && !charBit f c).length := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b => (finList 16).all (fun c =>
    decide (1 ≤ (nonzeroCharacters.filter fun f => !charBit f a && !charBit f b && !charBit f c).length)))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h a) b) c)

private theorem not_xor_eq (a b : Bool) : !(bxor a b) = (a == b) := by
  cases a <;> cases b <;> rfl

/-- Three nonzero pencil characters select the two consecutive pairs of slots
    of a four-cycle in full or skip each pair in full. -/
theorem four_cycle_slot_pairing (a b c d : Tagged) :
    3 ≤ (nonzeroCharacters.filter fun f =>
      (charBit f (restrictedTag a.tag) == charBit f (restrictedTag b.tag)) &&
      (charBit f (restrictedTag c.tag) == charBit f (restrictedTag d.tag))).length := by
  simpa only [charBit_xor, not_xor_eq] using
    cycle4_paired_character_count ((restrictedTag a.tag).xor (restrictedTag b.tag))
      ((restrictedTag c.tag).xor (restrictedTag d.tag))

/-- At least one nonzero pencil character has paired selections on six cycle slots. -/
theorem six_cycle_slot_pairing (a b c d e g : Tagged) :
    1 ≤ (nonzeroCharacters.filter fun f =>
      (charBit f (restrictedTag a.tag) == charBit f (restrictedTag b.tag)) &&
      (charBit f (restrictedTag c.tag) == charBit f (restrictedTag d.tag)) &&
      (charBit f (restrictedTag e.tag) == charBit f (restrictedTag g.tag))).length := by
  simpa only [charBit_xor, not_xor_eq] using
    cycle6_paired_character_count ((restrictedTag a.tag).xor (restrictedTag b.tag))
      ((restrictedTag c.tag).xor (restrictedTag d.tag))
      ((restrictedTag e.tag).xor (restrictedTag g.tag))

/-- The state records whether a run is in progress and whether its length is odd. -/
def oddRuns : List Bool → Option Bool → Bool
  | [], state => state.getD true
  | true :: rest, state => oddRuns rest (some (!state.getD false))
  | false :: rest, state => state.getD true && oddRuns rest none

/-- Consecutive full-graph tags are distinct and nonzero on the chosen field space. -/
def distinctNext (prev : Fin 16) : List (Fin 16) → Prop
  | [] => True
  | head :: tail => head ≠ 0 ∧ head ≠ prev ∧ distinctNext head tail

private def selectsBoth (a b f : Fin 16) : Bool :=
  charBit f a && charBit f b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem select_both (a b : Fin 16) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a) :
    ∃ f : Fin 16, charBit f a = true ∧ charBit f b = true := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
      (a == 0 || b == 0 || b == a) || (finList 16).any (selectsBoth a b))) = true := by decide
  have ht := forall_fin_of_all _ (forall_fin_of_all _ h a) b
  simp only [beq_iff_eq, Bool.or_eq_true, ha, hb, hab, false_or] at ht
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp ht
  simp only [selectsBoth, Bool.and_eq_true] at hf
  exact ⟨f, hf⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem forced_third (a b c : Fin 16) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ f : Fin 16, charBit f a = true ∧ charBit f b = true ∧ charBit f c = false := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
      (finList 16).all (fun c => (a == 0 || b == 0 || b == a || c == a || c == b) ||
        (finList 16).any (fun f => selectsBoth a b f && !charBit f c)))) = true := by decide
  have ht := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h a) b) c
  simp only [beq_iff_eq, Bool.or_eq_true, ha, hb, hab, hca, hcb, false_or] at ht
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp ht
  simp only [selectsBoth, Bool.and_eq_true, Bool.not_eq_true'] at hf
  exact ⟨f, hf.1.1, hf.1.2, hf.2⟩

/-- The tail after the first selected edge has even length if every character
    sees only odd active runs. -/
theorem path_tail_even (rest : List (Fin 16)) (a : Fin 16) (ha : a ≠ 0)
    (htags : distinctNext a rest)
    (hruns : ∀ f, charBit f a = true → oddRuns (rest.map (charBit f)) (some true) = true) :
    rest.length % 2 = 0 := by
  match rest with
  | [] => rfl
  | [b] =>
    obtain ⟨f, hfa, hfb⟩ := select_both a b ha htags.1 htags.2.1
    have hz := hruns f hfa
    simp [hfb, oddRuns] at hz
  | b :: c :: rest =>
    have hc : c = a := by
      by_cases h : c = a
      · exact h
      have hne := h
      obtain ⟨f, hfa, hfb, hfc⟩ := forced_third a b c ha htags.1 htags.2.1 hne htags.2.2.2.1
      have hz := hruns f hfa
      simp [hfb, hfc, oddRuns] at hz
    have hrest := htags.2.2.2.2
    subst c
    have hh := path_tail_even rest a ha hrest (fun f hf => by
      have h := hruns f hf
      cases hb : charBit f b <;> simpa [hf, hb, oddRuns] using h)
    simp only [List.length_cons]
    omega
termination_by rest.length

/-- A cycle contributes at most three tenths of its vertices to the
    weighted defect after the character projection losses. -/
theorem cycle_defect (n defect totalLoss : Nat)
    (hn : 4 ≤ n) (hd : defect ≤ 2)
    (hodd : n % 2 = 1 → defect ≤ 1)
    (hloss4 : n = 4 → defect = 2 → 6 ≤ totalLoss)
    (hloss6 : n = 6 → defect = 2 → 2 ≤ totalLoss) :
    30*defect ≤ 9*n + 4*totalLoss ∧
      (30*defect = 9*n + 4*totalLoss → n = 4 ∧ defect = 2) := by
  by_cases h4 : n = 4
  · by_cases he : defect = 2
    · have hl := hloss4 h4 he
      omega
    · omega
  by_cases h6 : n = 6
  · by_cases he : defect = 2
    · have hl := hloss6 h6 he
      omega
    · omega
  by_cases ho : n % 2 = 1
  · have hl := hodd ho
    omega
  · omega

/-- A cycle's weighted scalar budget, allowing deficient binary characters. -/
theorem cycle_with_slack (n defect projectionLoss binaryDefect : Nat)
    (hn : 4 ≤ n) (hd : defect ≤ 2) (hodd : n % 2 = 1 → defect ≤ 1)
    (h4 : n = 4 → defect = 2 → 6 ≤ projectionLoss + 2*binaryDefect)
    (h6 : n = 6 → defect = 2 → 2 ≤ projectionLoss + 2*binaryDefect) :
    30*defect ≤ 9*n + 4*projectionLoss + 18*binaryDefect := by
  have h := (cycle_defect n defect (projectionLoss + 2*binaryDefect) hn hd hodd h4 h6).1
  omega

/-- Accounting for the two shortest odd-order paths uses character slack. -/
theorem path_with_slack (n defect slack : Nat)
    (hn : 2 ≤ n) (hd : defect ≤ n % 2)
    (h3 : n = 3 → defect = 1 → 2 ≤ slack)
    (h5 : n = 5 → defect = 1 → 1 ≤ slack) :
    30*defect + 18 ≤ 9*n + 18*slack := by
  by_cases h : defect = 0
  · omega
  have hodd : n % 2 = 1 := by omega
  by_cases he : n = 3
  · have := h3 he (by omega)
    omega
  by_cases he' : n = 5
  · have := h5 he' (by omega)
    omega
  omega

/-- Large subcubic components only need the weighted kernel forcing bound. -/
theorem branch_with_slack (n e b defect : Nat)
    (hn : 11 ≤ n) (hb : b ≤ 4)
    (hleaf : (defect ≤ b+1 ∧ n ≤ e+1) ∨ (defect ≤ b+2 ∧ 2*e = 2*n+b)) :
    30*defect + 9*n ≤ 18*e + 18*b := by
  rcases hleaf with ⟨hl, he⟩ | ⟨hl, he⟩ <;> omega

/-- Final arithmetic on the current tuple, after component budgets have been added. -/
theorem frontier_39_43 (defect projectionLoss slack : Nat)
    (hslack : slack ≤ 4)
    (hcomponent : 30*defect ≤ 9*(2*39-43) + 4*projectionLoss + 18*slack)
    (hprojection : 390 + 4*projectionLoss ≤ 30*defect) : False := by omega

/-- Numerical consequence of the odd-path and weighted cycle defect cut. -/
theorem cap_pairs (P D defect totalLoss cycleVertices : Nat)
    (hpair : (P = 35 ∧ D = 50) ∨ (P = 36 ∧ D = 48))
    (hcycles : cycleVertices + D ≤ 2*P)
    (hprojection : 840 + 2*totalLoss ≤ 15*(D + defect))
    (hcomponent : 30*defect ≤ 9*cycleVertices + 4*totalLoss) :
    P = 35 ∧ D = 50 ∧ cycleVertices = 20 ∧
      30*defect = 9*cycleVertices + 4*totalLoss := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end Matmul4x4.Proofs.ParitySupport
