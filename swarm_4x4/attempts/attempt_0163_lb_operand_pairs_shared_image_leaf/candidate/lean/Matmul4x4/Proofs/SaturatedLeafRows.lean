import Matmul4x4.Proofs.CharacterCount

namespace Matmul4x4.Proofs.SaturatedLeafRows
open Pigeonhole CharacterCount

private theorem point_eq_of_sum_le {β : Type} {p q : β → Nat} (xs : List β)
    (hle : ∀ x ∈ xs, p x ≤ q x) (hs : sumList q xs ≤ sumList p xs) :
    ∀ x ∈ xs, p x = q x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hle a (by simp)
    have ht (x) (hx : x ∈ xs) := hle x (List.Mem.tail _ hx)
    have htail := sumList_le p q xs ht
    simp only [sumList_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x; omega
    · exact ih ht (by omega) x h

variable {α ρ : Type} [DecidableEq α]
variable (χ : Fin 16 → Fin 16 → Bool)
variable (h1 : ∀ a, sumList (fun f => b2n (χ f a)) (finList 16) ≤ 8)
variable (h2 : ∀ a b, sumList (fun f => b2n (χ f a || χ f b)) (finList 16) ≤ 12)
variable (rows : List ρ) (u v : ρ → α) (tag : ρ → Fin 16) (ks : List α)
variable (hk : ∀ r ∈ rows, u r ∈ ks ∧ v r ∈ ks)
variable (hfull : ∀ f : Fin 16, 0 < f.val → ∀ ys : List α,
    (∀ r ∈ rows, χ f (tag r) = true → u r ∈ ys ∧ v r ∈ ys) → 32 ≤ ys.length)

def occ := rows.map (fun r => (u r, tag r)) ++ rows.map (fun r => (v r, tag r))

include h1 h2 hk hfull in
theorem active_exact (hs : ks.length + 2 * rows.length ≤ 120) (f : Fin 16) (hf : 0 < f.val) :
    (activeKeys χ f ks (occ rows u v tag)).length = 32 := by
  let payload := occ rows u v tag
  have hu := activeKeys_bound χ h1 h2 ks payload
  have hp : payload.length = rows.length + rows.length := by simp [payload,occ]
  have hl (g : Fin 16) : (if g.val = 0 then 0 else 32) ≤ (activeKeys χ g ks payload).length := by
    split
    · omega
    · rename_i hg
      apply hfull g (by omega)
      intro r hr hb
      obtain ⟨hl,hr'⟩ := hk r hr
      exact ⟨mem_activeKeys χ g ks payload _ _ hl (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) hb,
        mem_activeKeys χ g ks payload _ _ hr' (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) hb⟩
  have ht : sumList (fun g : Fin 16 => if g.val = 0 then 0 else 32) (finList 16) = 480 := by decide
  have hz := point_eq_of_sum_le (p := fun g : Fin 16 => if g.val = 0 then 0 else 32)
    (q := fun g => (activeKeys χ g ks payload).length) (finList 16) (fun g _ => hl g)
    (by omega) f (mem_finList f)
  simpa [Nat.ne_of_gt hf, payload] using hz.symm

include h1 h2 hk hfull in
theorem each_row_active (hs : ks.length + 2 * rows.length ≤ 120) (r : ρ) (hr : r ∈ rows) :
    ∃ f, χ f (tag r) = true := by
  apply Classical.byContradiction
  intro hz
  obtain ⟨pre, post, he⟩ := List.append_of_mem hr
  subst rows
  have hsub (s : ρ) (hm : s ∈ pre ++ post) : s ∈ pre ++ r :: post := by
    rcases List.mem_append.mp hm with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.Mem.tail _ h)
  have ht := incidence χ h1 h2 (pre ++ post) u v tag ks
    (fun s hm => hk s (hsub s hm)) (by
      intro f hf ys hys
      apply hfull f hf ys
      intro s hmem hb
      rcases List.mem_append.mp hmem with h|h
      · exact hys s (List.mem_append_left _ h) hb
      · rcases List.mem_cons.mp h with he|h
        · subst s; exact False.elim (hz ⟨f,hb⟩)
        · exact hys s (List.mem_append_right _ h) hb)
  simp only [List.length_append, List.length_cons] at hs ht
  omega

end Matmul4x4.Proofs.SaturatedLeafRows
