import Matmul4x4.Proofs.CheapForms
import Matmul4x4.Proofs.FieldSpecialization

namespace Matmul4x4.Proofs.PairSaturation

open Matmul4x4.Spec
open Pigeonhole TierDecomp Algebra SpaceTime CharacterRows CharacterCount DistinctOperandList FourUse
open Classical

private theorem distinctCover {α : Type} (xs : List α) :
    ∃ ys : List α, NoDup ys ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[], trivial, fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys, hnd, hmem⟩ := ih
    by_cases ha : a ∈ ys
    · exact ⟨ys, hnd, fun x => by
        rw [List.mem_cons, ← hmem x]
        exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ ha) id⟩⟩
    · exact ⟨a :: ys, ⟨ha, hnd⟩, fun x => by simp only [List.mem_cons, hmem]⟩

noncomputable def directions (ws : List (LinVec × LinVec)) : List LinVec :=
  Classical.choose (distinctCover (operandList ws))

theorem directions_nodup (ws : List (LinVec × LinVec)) : NoDup (directions ws) :=
  (Classical.choose_spec (distinctCover (operandList ws))).1

theorem mem_directions (ws : List (LinVec × LinVec)) (x : LinVec) :
    x ∈ directions ws ↔ x ∈ operandList ws :=
  (Classical.choose_spec (distinctCover (operandList ws))).2 x

private theorem operands_in_directions (ws : List (LinVec × LinVec))
    (w : LinVec × LinVec) (h : w ∈ ws) : w.1 ∈ directions ws ∧ w.2 ∈ directions ws := by
  simp only [mem_directions]
  induction ws with
  | nil => simp at h
  | cons v ws ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp [operandList]
    · obtain ⟨hl, hr⟩ := ih ht
      simp [operandList, hl, hr]

/-- The exact product list and its distinct directions satisfy the scanner's
    lower incidence and upper read-budget bounds with the same value of D. -/
theorem direction_bounds (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      480 + 5 * frequent.length ≤ 4 * (directions ws).length + 8 * ws.length ∧
        2 * (ws.length + (buildCreations m [] p.ops).length) + 2 * (directions ws).length ≤
          opsReadsAbove 0 p + traceMulQZero 4 m p.ops + 36 := by
  dsimp only
  intro frequent hnd hfreq
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  refine ⟨FreshForms.frequent_operand_cover ws (directions ws) frequent
    (ExactProducts.spans_outputs p hr hc) (operands_in_directions ws) hnd hfreq, ?_⟩
  obtain ⟨full, cheap, hfull, hcheap, hcost, _⟩ := CheapScan.covers 4 p hr
  have hsub := ExactProducts.sublist p.ops m p.outputs
  have hf : (directions ws).length ≤ full.length := by
    apply noDup_sublist_le vZero (directions_nodup ws)
    intro x hx
    exact operandList_subset ws full (fun w hw => hfull w (hsub.subset hw)) x
      ((mem_directions ws x).mp hx)
  have hl : (directions ws).length ≤ cheap.length := by
    apply noDup_sublist_le vZero (directions_nodup ws)
    intro x hx
    exact operandList_subset ws cheap (fun w hw => hcheap w (hsub.subset hw)) x
      ((mem_directions ws x).mp hx)
  have hn : ws.length ≤ (collectEssMulWedges m p.ops p.outputs).length := hsub.length_le
  dsimp only [ws, m] at *
  omega

private theorem char_single (a : Fin 16) :
    sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8 := by
  have h : (finList 16).all (fun a => decide
    (sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8)) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ h a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem char_pair (a b : Fin 16) :
    sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12 := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b => decide
    (sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h a) b)

def occurrences (rows : List Row) : List (LinVec × Fin 16) :=
  rows.map (fun r => (r.u, r.tag)) ++ rows.map (fun r => (r.v, r.tag))

/-- Saturation of the exact list forces the binary character hypotheses on its
    distinct operand directions. The tags simultaneously represent all four
    constituent forms, so they can be specialized over an extension field. -/
theorem exact_saturated_rows (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let ks := directions ws
    ks.length + 2 * ws.length = 120 →
    ∃ rows : List Row,
      rows.map (fun r => (r.u,r.v)) = ws ∧
      (∀ f : Fin 16, selectedForm f rows = omegaMat4 (f16Mat f)) ∧
      (∀ i j : Fin 32, FieldSpecialization.weightedForm rows i j =
        FieldSpecialization.factoredBlock i j) ∧
      (∀ f : Fin 16, 0 < f.val → ∀ ys : List LinVec,
        (∀ r ∈ rows, charBit f r.tag = true → r.u ∈ ys ∧ r.v ∈ ys) → 32 ≤ ys.length) ∧
      (∀ f : Fin 16, 0 < f.val → (activeKeys charBit f ks (occurrences rows)).length = 32) ∧
      (∀ x ∈ ks,
        (∃ a : Fin 16, a ≠ 0 ∧ tags x (occurrences rows) = [a]) ∨
        (∃ a b : Fin 16, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ tags x (occurrences rows) = [a,b])) := by
  dsimp only
  intro hsat
  obtain ⟨_, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  obtain ⟨rows, hm, hforms, hfull⟩ := rows_exist_with_forms _ (ExactProducts.spans_outputs p hr hc)
  refine ⟨rows, hm, hforms, ?_, hfull, ?_⟩
  · intro i j
    exact (FieldSpecialization.weightedForm_target rows hforms i j).trans
      (FieldSpecialization.target_factored i j)
  apply saturated charBit char_single char_pair charBit_zero_tag (fun _ => rfl)
    rows Row.u Row.v Row.tag _ ?_ hfull
  · have hlen := congrArg List.length hm
    simp only [List.length_map] at hlen
    rw [hlen]
    exact hsat
  · intro r hr
    apply operands_in_directions _ (r.u,r.v)
    rw [← hm]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩

end Matmul4x4.Proofs.PairSaturation
