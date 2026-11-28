import Matmul4x4.Proofs.FreshForms

namespace Matmul4x4.Proofs.PairIntegration

open Pigeonhole Algebra

/-- An exclusion of the two remaining product/operand counts for common output wedges. -/
def Exclude : Prop := ∀ (ws : List (LinVec × LinVec)) (ks : List LinVec),
  (∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) →
  (∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks) →
  ¬ ((ws.length = 35 ∧ ks.length = 50) ∨ (ws.length = 36 ∧ ks.length = 48))

private theorem nodup_cover (xs : List LinVec) : ∃ ks : List LinVec,
    ks.Nodup ∧ ∀ x, x ∈ ks ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ks, hn, hm⟩ := ih
    by_cases ha : a ∈ ks
    · refine ⟨ks, hn, fun x => ?_⟩
      rw [List.mem_cons, ← hm]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ ha) id⟩
    · exact ⟨a::ks, List.nodup_cons.mpr ⟨ha,hn⟩, fun x => by simp only [List.mem_cons, hm]⟩

/-- A duplicate-free exact endpoint list is no longer than every physical operand cover. -/
theorem endpoint_cover (ws : List (LinVec × LinVec)) : ∃ ks : List LinVec,
    ks.Nodup ∧ (∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks) ∧
    (∀ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) → ks.length ≤ cc.length) := by
  obtain ⟨ks, hn, hm⟩ := nodup_cover (ws.map Prod.fst ++ ws.map Prod.snd)
  refine ⟨ks,hn,fun w hw => ⟨(hm _).2 (List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩)),
    (hm _).2 (List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩))⟩,?_⟩
  intro cc hc
  apply hn.length_le_of_subset
  intro x hx
  rcases List.mem_append.mp ((hm x).1 hx) with h | h <;> obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  · exact (hc w hw).1
  · exact (hc w hw).2

end Matmul4x4.Proofs.PairIntegration
