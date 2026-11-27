import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.CharacterCount

open Pigeonhole

private def tags {α : Type} [DecidableEq α] (k : α) (xs : List (α × Fin 16)) :=
  (xs.filter (fun o => o.1 == k)).map Prod.snd

private def rest {α : Type} [DecidableEq α] (k : α) (xs : List (α × Fin 16)) :=
  xs.filter (fun o => !(o.1 == k))

private theorem split_len {α : Type} [DecidableEq α] (k : α) (xs : List (α × Fin 16)) :
    (tags k xs).length + (rest k xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : (a.1 == k) <;> simpa [tags, rest, h, List.filter_cons, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ ih

/-- Retain one copy of each available vector selected for this character. -/
def activeKeys {α : Type} [DecidableEq α] (χ : Fin 16 → Fin 16 → Bool) (f : Fin 16) :
    List α → List (α × Fin 16) → List α
  | [], _ => []
  | k :: ks, xs =>
    let tail := activeKeys χ f ks (rest k xs)
    if (tags k xs).any (χ f) then k :: tail else tail

theorem mem_activeKeys {α : Type} [DecidableEq α] (χ : Fin 16 → Fin 16 → Bool)
    (f : Fin 16) (ks : List α) (xs : List (α × Fin 16)) (x : α) (i : Fin 16)
    (hk : x ∈ ks) (hx : (x,i) ∈ xs) (hi : χ f i = true) : x ∈ activeKeys χ f ks xs := by
  induction ks generalizing xs with
  | nil => simp at hk
  | cons k ks ih =>
    by_cases he : x = k
    · subst x
      have ht : i ∈ tags k xs :=
        List.mem_map.mpr ⟨(k,i), List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩
      simp [activeKeys, List.any_eq_true.mpr ⟨i, ht, hi⟩]
    · have hk' : x ∈ ks := (List.mem_cons.mp hk).resolve_left he
      have hx' : (x,i) ∈ rest k xs := List.mem_filter.mpr ⟨hx, by simp [he]⟩
      have htail := ih (rest k xs) hk' hx'
      unfold activeKeys
      split
      · exact List.Mem.tail _ htail
      · exact htail

private theorem tags_bound (χ : Fin 16 → Fin 16 → Bool)
    (h1 : ∀ a, sumList (fun f => b2n (χ f a)) (finList 16) ≤ 8)
    (h2 : ∀ a b, sumList (fun f => b2n (χ f a || χ f b)) (finList 16) ≤ 12)
    (ts : List (Fin 16)) :
    sumList (fun f => b2n (ts.any (χ f))) (finList 16) ≤ 4 + 4 * ts.length := by
  cases ts with
  | nil => simp [sumList_const, b2n]
  | cons a ts =>
    cases ts with
    | nil => simpa using h1 a
    | cons b ts =>
      cases ts with
      | nil => simpa using h2 a b
      | cons c ts =>
        have h := sumList_le (fun f => b2n ((a :: b :: c :: ts).any (χ f)))
          (fun _ => 1) (finList 16) (fun f _ => by unfold b2n; split <;> omega)
        rw [sumList_const, length_finList] at h
        simp only [List.length_cons]
        omega

theorem activeKeys_bound {α : Type} [DecidableEq α] (χ : Fin 16 → Fin 16 → Bool)
    (h1 : ∀ a, sumList (fun f => b2n (χ f a)) (finList 16) ≤ 8)
    (h2 : ∀ a b, sumList (fun f => b2n (χ f a || χ f b)) (finList 16) ≤ 12)
    (ks : List α) (xs : List (α × Fin 16)) :
    sumList (fun f => (activeKeys χ f ks xs).length) (finList 16) ≤ 4 * ks.length + 4 * xs.length := by
  induction ks generalizing xs with
  | nil => simp [activeKeys, sumList_const]
  | cons k ks ih =>
    have hc := tags_bound χ h1 h2 (tags k xs)
    have ht := ih (rest k xs)
    have hp := split_len k xs
    have he (f : Fin 16) : (activeKeys χ f (k :: ks) xs).length =
        b2n ((tags k xs).any (χ f)) + (activeKeys χ f ks (rest k xs)).length := by
      cases h : (tags k xs).any (χ f) <;> simp [h, activeKeys, b2n, Nat.add_comm]
    simp only [he, sumList_add, List.length_cons]
    omega

/-- The fifteen nonzero full-rank characters require 480 appearances, while a
    direction occurring in d operand positions covers at most 4 + 4d characters. -/
theorem incidence {α ρ : Type} [DecidableEq α] (χ : Fin 16 → Fin 16 → Bool)
    (h1 : ∀ a, sumList (fun f => b2n (χ f a)) (finList 16) ≤ 8)
    (h2 : ∀ a b, sumList (fun f => b2n (χ f a || χ f b)) (finList 16) ≤ 12)
    (rows : List ρ) (u v : ρ → α) (tag : ρ → Fin 16) (ks : List α)
    (hk : ∀ r ∈ rows, u r ∈ ks ∧ v r ∈ ks)
    (hfull : ∀ f : Fin 16, 0 < f.val → ∀ ys : List α,
      (∀ r ∈ rows, χ f (tag r) = true → u r ∈ ys ∧ v r ∈ ys) → 32 ≤ ys.length) :
    120 ≤ ks.length + 2 * rows.length := by
  let occ := rows.map (fun r => (u r, tag r)) ++ rows.map (fun r => (v r, tag r))
  have hu := activeKeys_bound χ h1 h2 ks occ
  have hl := sumList_le (fun f : Fin 16 => if f.val = 0 then 0 else 32)
    (fun f => (activeKeys χ f ks occ).length) (finList 16) (by
      intro f _
      by_cases hf : f.val = 0
      · simp [hf]
      simp only [if_neg hf]
      apply hfull f (by omega)
      intro r hr hbit
      obtain ⟨hur, hvr⟩ := hk r hr
      constructor
      · apply mem_activeKeys χ f ks occ _ (tag r) hur _ hbit
        exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      · apply mem_activeKeys χ f ks occ _ (tag r) hvr _ hbit
        exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have h480 : sumList (fun f : Fin 16 => if f.val = 0 then 0 else 32) (finList 16) = 480 := by decide
  have hocc : occ.length = rows.length + rows.length := by simp [occ]
  omega


private theorem tags_rest {α : Type} [DecidableEq α] {x k : α} (hne : x ≠ k)
    (xs : List (α × Fin 16)) : tags x (rest k xs) = tags x xs := by
  unfold tags rest
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases he : a.1 = x
  · simp [he, hne]
  · simp [he]

private theorem tags_le_fifteen (χ : Fin 16 → Fin 16 → Bool) (h0 : ∀ a, χ 0 a = false)
    (ts : List (Fin 16)) : sumList (fun f => b2n (ts.any (χ f))) (finList 16) ≤ 15 := by
  have hz : ts.any (χ 0) = false := List.any_eq_false.mpr (fun a _ => by simp [h0])
  have h := sumList_le (fun f => b2n (ts.any (χ f))) (fun f : Fin 16 => if f = 0 then 0 else 1)
    (finList 16) (by
      intro f _
      by_cases hf : f = 0
      · simp [hf, hz, b2n]
      · simp only [hf, ↓reduceIte, b2n]
        split <;> omega)
  exact Nat.le_trans h (by decide)

private theorem active_frequent {α : Type} [DecidableEq α] (χ : Fin 16 → Fin 16 → Bool)
    (h1 : ∀ a, sumList (fun f => b2n (χ f a)) (finList 16) ≤ 8)
    (h2 : ∀ a b, sumList (fun f => b2n (χ f a || χ f b)) (finList 16) ≤ 12)
    (h0 : ∀ a, χ 0 a = false) (ks : List α) (xs : List (α × Fin 16))
    (frequent : List α) (hnd : frequent.Nodup)
    (hf : ∀ x ∈ frequent, x ∈ ks ∧ 4 ≤ (tags x xs).length) :
    sumList (fun f => (activeKeys χ f ks xs).length) (finList 16) + 5 * frequent.length
      ≤ 4 * ks.length + 4 * xs.length := by
  induction ks generalizing frequent xs with
  | nil =>
    cases frequent with
    | nil => simp [activeKeys, sumList_const]
    | cons a l => exact False.elim (List.not_mem_nil ((hf a (List.Mem.head _)).1))
  | cons k ks ih =>
    have ht := ih (rest k xs) (frequent.erase k) (hnd.erase k) (by
      intro j hj
      obtain ⟨hne, hmem⟩ := hnd.mem_erase_iff.mp hj
      obtain ⟨hs, hd⟩ := hf j hmem
      exact ⟨(List.mem_cons.mp hs).resolve_left hne, (tags_rest hne xs) ▸ hd⟩)
    have hp := split_len k xs
    have he (f : Fin 16) : (activeKeys χ f (k :: ks) xs).length =
        b2n ((tags k xs).any (χ f)) + (activeKeys χ f ks (rest k xs)).length := by
      cases h : (tags k xs).any (χ f) <;> simp [h, activeKeys, b2n, Nat.add_comm]
    simp only [he, sumList_add, List.length_cons]
    by_cases hm : k ∈ frequent
    · have hc := tags_le_fifteen χ h0 (tags k xs)
      have hd := (hf k hm).2
      have hl := List.length_erase_of_mem hm
      omega
    · have hc := tags_bound χ h1 h2 (tags k xs)
      rw [List.erase_of_not_mem hm] at ht
      omega

private theorem row_count_le {α ρ : Type} [DecidableEq α] (rows : List ρ) (u v : ρ → α) (k : α) :
    (rows.filter (fun r => decide (u r = k ∨ v r = k))).length ≤
        (rows.filter (fun r => u r == k)).length + (rows.filter (fun r => v r == k)).length := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    by_cases hu : u a = k <;> by_cases hv : v a = k <;>
      simp [hu, hv] at ih ⊢ <;> omega

/-- An untouched direction occurs in at least four positions. Its appearances
    occupy at most the fifteen nonzero characters, supplying five additional counts. -/
theorem incidence_frequent {α ρ : Type} [DecidableEq α] (χ : Fin 16 → Fin 16 → Bool)
    (h1 : ∀ a, sumList (fun f => b2n (χ f a)) (finList 16) ≤ 8)
    (h2 : ∀ a b, sumList (fun f => b2n (χ f a || χ f b)) (finList 16) ≤ 12)
    (h0 : ∀ a, χ 0 a = false)
    (rows : List ρ) (u v : ρ → α) (tag : ρ → Fin 16) (ks : List α)
    (hk : ∀ r ∈ rows, u r ∈ ks ∧ v r ∈ ks)
    (hfull : ∀ f : Fin 16, 0 < f.val → ∀ ys : List α,
      (∀ r ∈ rows, χ f (tag r) = true → u r ∈ ys ∧ v r ∈ ys) → 32 ≤ ys.length)
    (frequent : List α) (hnd : frequent.Nodup)
    (hfreq : ∀ k ∈ frequent, 4 ≤ (rows.filter (fun r => decide (u r = k ∨ v r = k))).length) :
    480 + 5 * frequent.length ≤ 4 * ks.length + 8 * rows.length := by
  let occ := rows.map (fun r => (u r, tag r)) ++ rows.map (fun r => (v r, tag r))
  have hu := active_frequent χ h1 h2 h0 ks occ frequent hnd (by
    intro k hkm
    have hd := hfreq k hkm
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 4) hd)
    obtain ⟨hr, he⟩ := List.mem_filter.mp hr
    constructor
    · rcases of_decide_eq_true he with h | h
      · exact h ▸ (hk r hr).1
      · exact h ▸ (hk r hr).2
    · simpa [tags, occ, List.filter_append, List.filter_map, Function.comp_def] using
        Nat.le_trans hd (row_count_le rows u v k))
  have hl := sumList_le (fun f : Fin 16 => if f.val = 0 then 0 else 32)
    (fun f => (activeKeys χ f ks occ).length) (finList 16) (by
      intro f _
      by_cases hf : f.val = 0
      · simp [hf]
      simp only [if_neg hf]
      apply hfull f (by omega)
      intro r hr hbit
      obtain ⟨hur, hvr⟩ := hk r hr
      constructor
      · apply mem_activeKeys χ f ks occ _ (tag r) hur _ hbit
        exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      · apply mem_activeKeys χ f ks occ _ (tag r) hvr _ hbit
        exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have h480 : sumList (fun f : Fin 16 => if f.val = 0 then 0 else 32) (finList 16) = 480 := by decide
  have hocc : occ.length = rows.length + rows.length := by simp [occ]
  omega

end Matmul4x4.Proofs.CharacterCount
