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

private def keys : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then keys xs else a :: keys xs

private theorem keys_mem (a : α) (xs : List α) : a ∈ keys xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [keys]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [keys, ite_eq_left hx, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hx) id⟩
    · simp [keys, hx, ih]

private theorem keys_nodup (xs : List α) : (keys xs).Nodup := by
  induction xs with
  | nil => simp [keys]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp [keys, hx, ih]
    · simp [keys, hx, ih, keys_mem]

private theorem delta (x : α) (xs : List α) :
    sumList (fun t => b2n (x == t)) xs = xs.count x := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    by_cases h : x = t
    · subst t; simp [ih, Nat.add_comm]
    · simp [beq_false_of_ne' h, Ne.symm h, ih]

private theorem weight_le (xs bag : List α) (h : xs.Nodup) :
    sumList (fun t => bag.count t) xs ≤ bag.length := by
  induction bag with
  | nil => simp [sumList_const]
  | cons a bag ih =>
    have he (x : α) : (a :: bag).count x = b2n (a == x) + bag.count x := by
      by_cases h : a = x
      · subst x; simp [Nat.add_comm]
      · simp [b2n,h]
    simp only [he, sumList_add, delta, List.length_cons]
    have hh := List.nodup_iff_count.mp h a
    omega

private def ends (rs : List ρ) (u v : ρ → α) := rs.map u ++ rs.map v

private theorem count_head (k : α) (r : ρ) (rs : List ρ) :
    (ends (r::rs) u v).count k = b2n (u r == k) + b2n (v r == k) + (ends rs u v).count k := by
  by_cases hu : u r = k <;> by_cases hv : v r = k <;> simp [b2n, ends, hu, hv, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc]

private theorem split_single (k : α) (rs : List ρ) (h : (ends rs u v).count k = 1) :
    ∃ r pre post, rs = pre ++ r :: post ∧
      ((u r = k ∧ v r ≠ k) ∨ (v r = k ∧ u r ≠ k)) ∧
      ∀ s ∈ pre ++ post, u s ≠ k ∧ v s ≠ k := by
  induction rs with
  | nil => simp [ends] at h
  | cons a rs ih =>
    rw [count_head] at h
    have hnone (hz : (ends rs u v).count k = 0) (s) (hs : s ∈ rs) : u s ≠ k ∧ v s ≠ k := by
      have hn := List.count_eq_zero.mp hz
      constructor
      · intro he; apply hn; rw [←he]; exact List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
      · intro he; apply hn; rw [←he]; exact List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
    by_cases hu : u a = k <;> by_cases hv : v a = k
    · simp [b2n,hu,hv] at h; omega
    · refine ⟨a,[],rs,rfl,Or.inl ⟨hu,hv⟩,hnone ?_⟩
      simp [b2n,hu,hv] at h; omega
    · refine ⟨a,[],rs,rfl,Or.inr ⟨hv,hu⟩,hnone ?_⟩
      simp [b2n,hu,hv] at h; omega
    · obtain ⟨r,pre,post,e,orient,other⟩ := ih (by simpa [b2n,hu,hv] using h)
      refine ⟨r,a::pre,post,by simp [e],orient,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with he|hm
      · subst s; exact ⟨hu,hv⟩
      · exact other s hm

include h1 h2 hfull in
theorem leaf (D : Nat) (he : D + 2 * rows.length = 120) (hD : rows.length < D) :
    ∃ k r pre post, rows = pre ++ r :: post ∧
      ((u r = k ∧ v r ≠ k) ∨ (v r = k ∧ u r ≠ k)) ∧
      ∀ s ∈ pre ++ post, u s ≠ k ∧ v s ≠ k := by
  let bag := ends rows u v
  let ks' := keys bag
  have hk' (r) (hr : r ∈ rows) : u r ∈ ks' ∧ v r ∈ ks' := by
    constructor
    · apply (keys_mem _ _).mpr; exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    · apply (keys_mem _ _).mpr; exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have hlen := incidence χ h1 h2 rows u v tag ks' hk' hfull
  have hcard : bag.length = 2 * rows.length := by simp [bag, ends]; omega
  have hex : ∃ k ∈ ks', bag.count k = 1 := by
    apply Classical.byContradiction
    intro hn
    have hsum := sumList_le (fun _ : α => 2) (fun k => bag.count k) ks' (by
      intro k hm
      have hm' := (keys_mem k bag).mp hm
      have hpos : 0 < bag.count k := List.count_pos_iff.mpr hm'
      have hne : bag.count k ≠ 1 := fun heq => hn ⟨k,hm,heq⟩
      change 2 ≤ bag.count k
      omega)
    rw [sumList_const] at hsum
    have hw := weight_le ks' bag (keys_nodup bag)
    omega
  obtain ⟨k,_,hk1⟩ := hex
  exact ⟨k,split_single u v k rows hk1⟩

end Matmul4x4.Proofs.SaturatedLeafRows
