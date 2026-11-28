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

/-- The state records whether a run is in progress and whether its length is odd. -/
def oddRuns : List Bool → Option Bool → Bool
  | [], state => state.getD true
  | true :: rest, state => oddRuns rest (some (!state.getD false))
  | false :: rest, state => state.getD true && oddRuns rest none

/-- Consecutive full-graph tags are distinct and nonzero on the chosen field space. -/
def distinctNext (prev : Fin 16) : List (Fin 16) → Prop
  | [] => True
  | head :: tail => head ≠ 0 ∧ head ≠ prev ∧ distinctNext head tail

open CharacterRows (charBit)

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
