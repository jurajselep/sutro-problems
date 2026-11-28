import Matmul4x4.Proofs.CharacterCount
import Matmul4x4.Proofs.InverseLeaf
import Matmul4x4.Proofs.LeafCharacterInverses

section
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

/-- Number of distinct physical operand directions. -/
def distinctCount := (keys (ends rows u v)).length

/-- A physical cover attaining the distinct count. -/
theorem distinct_cover : ∃ ks : List α, ks.length = distinctCount rows u v ∧
    ∀ r ∈ rows, u r ∈ ks ∧ v r ∈ ks := by
  refine ⟨keys (ends rows u v),rfl,?_⟩
  intro r hr
  constructor
  · apply (keys_mem _ _).mpr; exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · apply (keys_mem _ _).mpr; exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

/-- An exact cover has each distinct operand direction once, with a witnessing product. -/
theorem exact_cover : ∃ ks : List α, ks.Nodup ∧ ks.length = distinctCount rows u v ∧
    (∀ r ∈ rows, u r ∈ ks ∧ v r ∈ ks) ∧
    (∀ k ∈ ks, ∃ r ∈ rows, u r = k ∨ v r = k) := by
  refine ⟨keys (ends rows u v), keys_nodup _, rfl, ?_, ?_⟩
  · intro r hr
    exact ⟨(keys_mem _ _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),
      (keys_mem _ _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
  · intro k hk
    rcases List.mem_append.mp ((keys_mem _ _).mp hk) with h | h
    · obtain ⟨r,hr,hu⟩ := List.mem_map.mp h
      exact ⟨r,hr,Or.inl hu⟩
    · obtain ⟨r,hr,hv⟩ := List.mem_map.mp h
      exact ⟨r,hr,Or.inr hv⟩

/-- Every cover of all physical endpoints has at least the distinct count. -/
theorem distinct_le_cover (ys : List α) (h : ∀ r ∈ rows, u r ∈ ys ∧ v r ∈ ys) :
    distinctCount rows u v ≤ ys.length := by
  apply (keys_nodup (ends rows u v)).length_le_of_subset
  intro k hk
  have hm := (keys_mem k _).mp hk
  rcases List.mem_append.mp hm with hu|hv
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact (h r hr).1
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact (h r hr).2

theorem distinct_map_pairs : distinctCount (rows.map (fun r => (u r,v r))) Prod.fst Prod.snd =
    distinctCount rows u v := by
  simp [distinctCount,ends,List.map_map,Function.comp_def]

private theorem shared_weight (bag xs : List α) (hmem : ∀ t ∈ xs, t ∈ bag) :
    xs.length + (xs.filter (fun t => decide (2 ≤ bag.count t))).length ≤
      sumList (fun t => bag.count t) xs := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have ht := ih (fun t hm => hmem t (List.Mem.tail _ hm))
    have hp : 0 < bag.count t := List.count_pos_iff.mpr (hmem t (List.Mem.head _))
    by_cases hh : 2 ≤ bag.count t <;> simp [hh] <;> omega

include hfull in
private theorem active_leaf_of_few (e : Fin 16) (he : 0 < e.val)
    (hsmall' : ((keys (ends rows u v)).filter (fun k => decide (2 ≤ (ends rows u v).count k))).length < 32) :
    ∃ k r pre post, χ e (tag r) = true ∧ rows = pre ++ r :: post ∧
      ((u r = k ∧ v r ≠ k) ∨ (v r = k ∧ u r ≠ k)) ∧
      ∀ s ∈ pre ++ post, u s ≠ k ∧ v s ≠ k := by
  let bag := ends rows u v
  let all := keys bag
  let shared := all.filter (fun k => decide (2 ≤ bag.count k))
  change shared.length < 32 at hsmall'
  have lack : ∃ s ∈ rows, χ e (tag s) = true ∧ (u s ∉ shared ∨ v s ∉ shared) := by
    apply Classical.byContradiction
    intro hn
    have hbig := hfull e he shared (by
      intro s hm hb
      constructor
      · exact Classical.byContradiction (fun h => hn ⟨s,hm,hb,Or.inl h⟩)
      · exact Classical.byContradiction (fun h => hn ⟨s,hm,hb,Or.inr h⟩))
    omega
  obtain ⟨s,hs,hbit,unshared⟩ := lack
  have one (k : α) (hm : k ∈ bag) (hn : k ∉ shared) : bag.count k = 1 := by
    have hp : 0 < bag.count k := List.count_pos_iff.mpr hm
    have hlow : ¬2 ≤ bag.count k := fun hc =>
      hn (List.mem_filter.mpr ⟨(keys_mem _ _).mpr hm, decide_eq_true hc⟩)
    omega
  have hex : ∃ k, (u s = k ∨ v s = k) ∧ bag.count k = 1 := by
    rcases unshared with hu|hv
    · exact ⟨u s, Or.inl rfl, one _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)) hu⟩
    · exact ⟨v s, Or.inr rfl, one _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)) hv⟩
  obtain ⟨k,hskey,hk⟩ := hex
  obtain ⟨r,pre,post,hrows,hor,hother⟩ := split_single u v k rows hk
  have hsame : s = r := by
    rw [hrows] at hs
    have exclude (h : s ∈ pre ++ post) : False := hskey.elim (hother s h).1 (hother s h).2
    rcases List.mem_append.mp hs with h|h
    · exact (exclude (List.mem_append_left _ h)).elim
    · rcases List.mem_cons.mp h with h|h
      · exact h
      · exact (exclude (List.mem_append_right _ h)).elim
  exact ⟨k,r,pre,post,hsame ▸ hbit,hrows,hor,hother⟩

include hfull in
theorem active_leaf (e : Fin 16) (he : 0 < e.val)
    (hsmall : 2*rows.length < 32 + distinctCount rows u v) :
    ∃ k r pre post, χ e (tag r) = true ∧ rows = pre ++ r :: post ∧
      ((u r = k ∧ v r ≠ k) ∨ (v r = k ∧ u r ≠ k)) ∧
      ∀ s ∈ pre ++ post, u s ≠ k ∧ v s ≠ k := by
  apply active_leaf_of_few χ rows u v tag hfull e he
  let bag := ends rows u v
  let all := keys bag
  have hbound := weight_le all bag (keys_nodup bag)
  have hw := shared_weight bag all (fun t ht => (keys_mem _ _).mp ht)
  have hsize : bag.length = 2*rows.length := by simp [bag, ends]; omega
  have hD : all.length = distinctCount rows u v := rfl
  change (all.filter (fun k => decide (2 ≤ bag.count k))).length < 32
  omega

private theorem frequent_shared_weight (bag xs freq : List α) (nd : freq.Nodup)
    (hmem : ∀ t ∈ xs, t ∈ bag) (hf : ∀ k ∈ freq, k ∈ xs ∧ 4 ≤ bag.count k) :
    xs.length + (xs.filter (fun t => decide (2 ≤ bag.count t))).length + 2*freq.length ≤
      sumList (fun t => bag.count t) xs := by
  induction xs generalizing freq with
  | nil =>
    cases freq with
    | nil => simp
    | cons k ks => exact (List.not_mem_nil (hf k (List.Mem.head _)).1).elim
  | cons k xs ih =>
    have ht := ih (freq.erase k) (nd.erase k) (fun t hm => hmem t (List.Mem.tail _ hm)) (by
      intro j hj
      obtain ⟨hne,hm⟩ := nd.mem_erase_iff.mp hj
      have hh := hf j hm
      exact ⟨(List.mem_cons.mp hh.1).resolve_left hne, hh.2⟩)
    have hp : 0 < bag.count k := List.count_pos_iff.mpr (hmem k (List.Mem.head _))
    by_cases hm : k ∈ freq
    · have hd := (hf k hm).2
      have h2 : 2 ≤ bag.count k := by omega
      have hl := List.length_erase_of_mem hm
      simp [h2]; omega
    · rw [List.erase_of_not_mem hm] at ht
      by_cases h : 2 ≤ bag.count k <;> simp [h] <;> omega

private theorem row_degree_le (k : α) (rs : List ρ) :
    (rs.filter (fun r => decide (u r = k ∨ v r = k))).length ≤ (ends rs u v).count k := by
  induction rs with
  | nil => simp [ends]
  | cons r rs ih =>
    rw [count_head]; by_cases hu : u r = k <;> by_cases hv : v r = k <;>
      simp [hu,hv,b2n] at ih ⊢ <;> omega

include hfull in
theorem active_leaf_frequent (e : Fin 16) (he : 0 < e.val)
    (freq : List α) (nd : freq.Nodup)
    (hf : ∀ k ∈ freq, 4 ≤ (rows.filter (fun r => decide (u r = k ∨ v r = k))).length)
    (hsmall : 2*rows.length < 32 + distinctCount rows u v + 2*freq.length) :
    ∃ k r pre post, χ e (tag r) = true ∧ rows = pre ++ r :: post ∧
      ((u r = k ∧ v r ≠ k) ∨ (v r = k ∧ u r ≠ k)) ∧
      ∀ s ∈ pre ++ post, u s ≠ k ∧ v s ≠ k := by
  apply active_leaf_of_few χ rows u v tag hfull e he
  let bag := ends rows u v
  let all := keys bag
  have hbound := weight_le all bag (keys_nodup bag)
  have hw := frequent_shared_weight bag all freq nd (fun t ht => (keys_mem _ _).mp ht) (by
    intro k hm
    have hd : 4 ≤ bag.count k := Nat.le_trans (hf k hm) (row_degree_le u v k rows)
    exact ⟨(keys_mem k bag).mpr (List.count_pos_iff.mp (by omega)),hd⟩)
  have hsize : bag.length = 2*rows.length := by simp [bag, ends]; omega
  have hD : all.length = distinctCount rows u v := rfl
  change (all.filter (fun k => decide (2 ≤ bag.count k))).length < 32
  omega

end Matmul4x4.Proofs.SaturatedLeafRows
end

section
namespace Matmul4x4.Proofs.StrictIncidence
open Pigeonhole Algebra CharacterRows CharacterCount CharacterIntersection InverseLeaf

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem singleTest : (finList 16).all (fun a => decide
    (sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8)) = true := by decide
private theorem doubleTest : (finList 16).all (fun a => (finList 16).all (fun b => decide
    (sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12))) = true := by decide
private theorem singleCount (a : Fin 16) : sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8 :=
  of_decide_eq_true (forall_fin_of_all _ singleTest a)
private theorem doubleCount (a b : Fin 16) :
    sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12 :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ doubleTest a) b)

private theorem no_leaf (rows : List Row) (ks : List LinVec) (u v : LinVec) (r : Row)
    (hr : r ∈ rows) (hu : r.u = u ∨ r.v = u)
    (hn : ∀ s ∈ rows, (s.u = u → s.v = v) ∧ (s.v = u → s.u = v))
    (hk : ∀ s ∈ rows, s.u ∈ ks ∧ s.v ∈ ks)
    (hs : ks.length + 2 * rows.length ≤ 120)
    (he : ∀ f : Fin 16, selected f rows = omegaMat4 (f16Mat f)) : False := by
  classical
  have full (f : Fin 16) (hf : 0 < f.val) (ys : List LinVec)
      (hy : ∀ s ∈ rows, charBit f s.tag = true → s.u ∈ ys ∧ s.v ∈ ys) : 32 ≤ ys.length := by
    obtain ⟨_, hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [← he]; exact selected_iota f rows ys hy i
  obtain ⟨t, ht⟩ := SaturatedLeafRows.each_row_active charBit singleCount doubleCount rows
    Row.u Row.v Row.tag ks hk full hs r hr
  have htt : 0 < r.tag.val := by
    apply Classical.byContradiction
    intro hz
    have heq : r.tag = 0 := Fin.ext (by omega)
    rw [heq] at ht
    have hzero : ∀ f : Fin 16, charBit f 0 = false := by decide
    rw [hzero] at ht; contradiction
  have hit (f : Fin 16) (hf : 0 < f.val) (hbit : charBit f r.tag = true) :
      pairing v (applyForm (invForm f) u) = true := by
    let occ := SaturatedLeafRows.occ rows Row.u Row.v Row.tag
    let active := activeKeys charBit f ks occ
    have hsize : active.length = 32 :=
      SaturatedLeafRows.active_exact charBit singleCount doubleCount rows Row.u Row.v Row.tag ks hk full hs f hf
    have hcover (s : Row) (hm : s ∈ rows) (hb : charBit f s.tag = true) : s.u ∈ active ∧ s.v ∈ active := by
      exact ⟨mem_activeKeys charBit f ks occ _ s.tag (hk s hm).1
                (List.mem_append_left _ (List.mem_map.mpr ⟨s,hm,rfl⟩)) hb,
             mem_activeKeys charBit f ks occ _ s.tag (hk s hm).2
                (List.mem_append_right _ (List.mem_map.mpr ⟨s,hm,rfl⟩)) hb⟩
    have hmem : u ∈ active := by
      rcases hu with l|l
      · exact l ▸ (hcover r hr hbit).1
      · exact l ▸ (hcover r hr hbit).2
    apply pairing_of_leaf f hf rows active u v _ hmem hsize hcover hn (he f)
    rw [he, ← form_eq]
    exact apply_inverse f hf u
  obtain ⟨f,g,h,hf,hg,hh,ft,gt,ht',tr⟩ := inverse_zero_triple r.tag htt
  exact triple_contradiction _ _ _ u v tr (hit f hf ft) (hit g hg gt) (hit h hh ht')

/-- For a spanning product list with more covering directions than product
slots, equality in the 120-character incidence inequality is impossible. -/
theorem strict_cover (ws : List (LinVec × LinVec)) (ks : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hcov : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hmore : ws.length < ks.length) : 120 < ks.length + 2 * ws.length := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨rows, hm, he⟩ := expansion_exists ws hspan
  have hlen : rows.length = ws.length := by rw [← hm, List.length_map]
  have hk (s : Row) (hs : s ∈ rows) : s.u ∈ ks ∧ s.v ∈ ks := by
    apply hcov (s.u,s.v)
    rw [← hm]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have full (f : Fin 16) (hf : 0 < f.val) (ys : List LinVec)
      (hy : ∀ s ∈ rows, charBit f s.tag = true → s.u ∈ ys ∧ s.v ∈ ys) : 32 ≤ ys.length := by
    obtain ⟨_, hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [← he]; exact selected_iota f rows ys hy i
  have hs := incidence charBit singleCount doubleCount rows Row.u Row.v Row.tag ks hk full
  obtain ⟨k,r,pre,post,split,orient,other⟩ := SaturatedLeafRows.leaf charBit singleCount doubleCount
    rows Row.u Row.v Row.tag full ks.length (by omega) (by omega)
  have mem : r ∈ rows := by rw [split]; exact List.mem_append_right _ (List.Mem.head _)
  have uniq (s : Row) (hm : s ∈ rows) : s = r ∨ (s.u ≠ k ∧ s.v ≠ k) := by
    rw [split] at hm
    rcases List.mem_append.mp hm with h|h
    · exact Or.inr (other s (List.mem_append_left _ h))
    · rcases List.mem_cons.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (other s (List.mem_append_right _ h))
  rcases orient with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · apply no_leaf rows ks k r.v r mem (Or.inl hu) _ hk (by omega) he
    intro s hm; rcases uniq s hm with rfl | ⟨ls,rs⟩
    · exact ⟨fun _ => rfl, fun h => (hv h).elim⟩
    · exact ⟨fun h => (ls h).elim, fun h => (rs h).elim⟩
  · apply no_leaf rows ks k r.u r mem (Or.inr hv) _ hk (by omega) he
    intro s hm; rcases uniq s hm with rfl | ⟨ls,rs⟩
    · exact ⟨fun h => (hu h).elim, fun _ => rfl⟩
    · exact ⟨fun h => (ls h).elim, fun h => (rs h).elim⟩

end Matmul4x4.Proofs.StrictIncidence
end
