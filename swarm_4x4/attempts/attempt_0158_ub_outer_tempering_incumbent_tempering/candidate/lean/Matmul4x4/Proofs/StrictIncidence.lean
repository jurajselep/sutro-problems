import Matmul4x4.Proofs.LeafCharacterInverses
import Matmul4x4.Proofs.SaturatedLeafRows
import Matmul4x4.Proofs.FreshForms

namespace Matmul4x4.Proofs.StrictIncidence

open Pigeonhole Algebra CharacterRows CharacterIntersection CharacterCount SaturatedLeafRows
open Classical

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem single :
    ∀ a, sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8 := by decide

private theorem pair :
    ∀ a b, sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12 := by decide

private theorem selected_iota (rs : List Row) (f : Fin 16) (ys : List LinVec)
    (hy : ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ys ∧ r.v ∈ ys) (i : Fin 32) :
    InSpan linXorMod ys (iota (selected f rs) i) := by
  induction rs with
  | nil => exact inSpan_zero linXorMod ys
  | cons r rs ih =>
    by_cases hb : charBit f r.tag = true
    · rw [selected, if_pos hb]
      change InSpan linXorMod ys (vAdd (iota (wedge r.u r.v) i) (iota (selected f rs) i))
      have hr := hy r (by simp) hb
      rw [iota_wedge]
      exact inSpan_add linXorMod ys (inSpan_add linXorMod ys
        (inSpan_vScale ys _ (inSpan_mem linXorMod ys hr.2))
        (inSpan_vScale ys _ (inSpan_mem linXorMod ys hr.1)))
        (ih (fun s hs => hy s (by simp [hs])))
    · rw [selected, if_neg hb]
      exact ih (fun s hs => hy s (by simp [hs]))

private theorem selected_rank (rs : List Row)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Fin 16) (hf : 0 < f.val) (ys : List LinVec)
    (hy : ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ys ∧ r.v ∈ ys) :
    32 ≤ ys.length := by
  obtain ⟨_, hab, hba⟩ := f16Mat_invertible f hf
  exact invertible_mat4_imDim_32 hab hba ys (fun i => he f ▸ selected_iota rs f ys hy i)

private def ends (rs : List Row) : List LinVec :=
  rs.flatMap (fun r => [r.u, r.v])

private theorem ends_length (rs : List Row) : (ends rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ([r.u, r.v] ++ ends rs).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem indicator_le {α : Type} [DecidableEq α] (a : α) (keys : List α)
    (hn : keys.Nodup) : sumList (fun x => if a == x then 1 else 0) keys ≤ 1 := by
  induction keys with
  | nil => simp [sumList]
  | cons b bs ih =>
    by_cases eq : a = b
    · subst a
      have hz := sumList_le (fun x => if b == x then 1 else 0) (fun _ => 0) bs (by
        intro x hx
        have hne : b ≠ x := fun he => (List.nodup_cons.mp hn).1 (he ▸ hx)
        simp [hne])
      simp only [sumList_const, Nat.zero_mul] at hz
      simp only [sumList_cons, beq_self_eq_true, if_true]
      omega
    · simp only [sumList_cons, beq_false_of_ne eq, Bool.false_eq_true, if_false, Nat.zero_add]
      exact ih hn.tail

private theorem count_sum_le {α : Type} [DecidableEq α] (xs keys : List α)
    (hn : keys.Nodup) : sumList (fun x => xs.count x) keys ≤ xs.length := by
  induction xs with
  | nil => simp [sumList_const]
  | cons a xs ih =>
    have hh := indicator_le a keys hn
    simp only [List.count_cons, sumList_add, List.length_cons]
    omega

private noncomputable def keys : List LinVec → List LinVec
  | [] => []
  | x :: xs => if x ∈ keys xs then keys xs else x :: keys xs

private theorem mem_keys (x : LinVec) (xs : List LinVec) : x ∈ keys xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a ∈ keys xs
    · have ha := (ih a).mp h
      simp only [keys, if_pos h, List.mem_cons, ih x]
      exact ⟨Or.inr, fun hh => hh.elim (fun e => e ▸ ha) id⟩
    · simp [keys, h, ih x]

private theorem keys_nodup (xs : List LinVec) : (keys xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    by_cases h : a ∈ keys xs
    · simpa [keys, h] using ih
    · simpa [keys, h] using List.nodup_cons.mpr ⟨h, ih⟩

private theorem leaf_exists (rs : List Row) (hp : rs.length < (keys (ends rs)).length) :
    ∃ k ∈ ends rs, (ends rs).count k = 1 := by
  apply Classical.byContradiction
  intro h
  have hnd := keys_nodup (ends rs)
  have hc := count_sum_le (ends rs) (keys (ends rs)) hnd
  have hl := sumList_le (fun _ : LinVec => 2) (fun x => (ends rs).count x)
    (keys (ends rs)) (by
      intro x hx
      have hm := (mem_keys x (ends rs)).mp hx
      have hpos := List.count_pos_iff.mpr hm
      have hne : (ends rs).count x ≠ 1 := fun eq => h ⟨x, hm, eq⟩
      omega)
  rw [sumList_const] at hl
  rw [ends_length] at hc
  omega

private theorem active_mem (rs : List Row) (ks : List LinVec)
    (hk : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) (f : Fin 16) :
    ∀ r ∈ rs, charBit f r.tag = true →
      r.u ∈ activeKeys charBit f ks (occ rs Row.u Row.v Row.tag) ∧
      r.v ∈ activeKeys charBit f ks (occ rs Row.u Row.v Row.tag) := by
  intro r hr hb
  exact ⟨mem_activeKeys charBit f ks _ _ r.tag (hk r hr).1
      (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) hb,
    mem_activeKeys charBit f ks _ _ r.tag (hk r hr).2
      (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) hb⟩

private def dot (u v : LinVec) : Bool :=
  parity (finList 32) (fun j => u j && v j)

private theorem dot_add (u v w : LinVec) :
    dot u (vAdd v w) = bxor (dot u v) (dot u w) := by
  unfold dot vAdd
  rw [← parity_xor]
  apply parity_congr
  intro j _
  cases u j <;> cases v j <;> cases w j <;> rfl

private theorem leaf_pair (rs : List Row) (ys : List LinVec) (r : Row) (hr : r ∈ rs)
    (k : LinVec) (hone : (ends rs).count k = 1) (f : Fin 16)
    (hf : 0 < f.val) (hb : charBit f r.tag = true)
    (hsel : selected f rs = omegaMat4 (f16Mat f))
    (hlen : ys.length = 32)
    (hy : ∀ s ∈ rs, charBit f s.tag = true → s.u ∈ ys ∧ s.v ∈ ys)
    (hside : r.u = k ∨ r.v = k) :
    dot (if r.u = k then r.v else r.u) (applyForm (invForm f) k) = true := by
  classical
  let x := applyForm (invForm f) k
  have hfx : applyForm (selected f rs) x = k := by
    rw [hsel, ← form_eq]
    exact apply_inverse f hf k
  have hmem := hy r hr hb
  have hk : k ∈ ys := by
    rcases hside with h|h
    · exact h ▸ hmem.1
    · exact h ▸ hmem.2
  let zs := ys.filter (fun a => decide (a ≠ k))
  have hzlen : zs.length < ys.length := by
    obtain ⟨pre, post, he⟩ := List.append_of_mem hk
    simp only [zs, he, List.filter_append, List.filter_cons, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, if_false, List.length_append, List.length_cons]
    have hpre := List.length_filter_le (p := fun a => decide (a ≠ k)) pre
    have hpost := List.length_filter_le (p := fun a => decide (a ≠ k)) post
    change (List.filter (fun a => decide (a ≠ k)) pre).length +
      (List.filter (fun a => decide (a ≠ k)) post).length < pre.length + (post.length+1)
    omega
  have nz (s : Row) (hs : s ∈ rs) :
      (s.u = k → s.v ≠ k) ∧ (s.v = k → s.u ≠ k) := by
    obtain ⟨pre,post,h⟩ := List.append_of_mem hs
    rw [h] at hone
    simp only [ends, List.flatMap_append, List.flatMap_cons, List.count_append,
      List.count_cons, List.count_nil] at hone
    constructor <;> intro e₁ e₂ <;> simp [e₁,e₂] at hone <;> omega
  have unique (s : Row) (hs : s ∈ rs) (hsk : s.u = k ∨ s.v = k) : s = r := by
    obtain ⟨pre,post,h⟩ := List.append_of_mem hr
    have hz : ∀ l : List Row, (∃ a ∈ l, a.u = k ∨ a.v = k) → 0 < (ends l).count k := by
      intro l ⟨a,ha,hak⟩
      apply List.count_pos_iff.mpr
      apply List.mem_flatMap.mpr
      exact ⟨a, ha, by simpa [eq_comm] using hak⟩
    rw [h] at hs hone
    have hp : 0 < ([r.u, r.v] : List LinVec).count k := by
      apply List.count_pos_iff.mpr
      simpa [eq_comm] using hside
    simp only [ends, List.flatMap_append, List.flatMap_cons, List.count_append] at hone
    rcases List.mem_append.mp hs with hs | hs
    · have hh := hz pre ⟨s, hs, hsk⟩
      unfold ends at hh
      omega
    · rcases List.mem_cons.mp hs with hs | hs
      · exact hs
      · have hh := hz post ⟨s, hs, hsk⟩
        unfold ends at hh
        omega
  apply Classical.byContradiction
  intro hdot
  have hdot' : dot (if r.u = k then r.v else r.u) x = false := by
    exact Bool.eq_false_iff.mpr hdot
  have hks : InSpan linXorMod zs k := by
    rw [← hfx]
    apply apply_selected_span
    intro s hs hbs
    obtain ⟨hu,hv⟩ := hy s hs hbs
    have hm (a : LinVec) (ha : a ∈ ys) (hne : a ≠ k) : InSpan linXorMod zs a :=
      inSpan_mem linXorMod zs (List.mem_filter.mpr ⟨ha, by exact decide_eq_true hne⟩)
    rw [applyForm_wedge]
    change InSpan linXorMod zs (vAdd (vScale (dot s.v x) s.u) (vScale (dot s.u x) s.v))
    apply inSpan_add linXorMod zs
    · by_cases he : s.u = k
      · have eq := unique s hs (Or.inl he)
        subst s
        simp only [if_pos he] at hdot'
        rw [hdot']
        have hz : vScale false r.u = vZero := by funext i; rfl
        rw [hz]
        exact inSpan_zero linXorMod zs
      · exact inSpan_vScale zs _ (hm _ hu he)
    · by_cases he : s.v = k
      · have eq := unique s hs (Or.inr he)
        subst s
        simp only [if_neg ((nz r hr).2 he)] at hdot'
        rw [hdot']
        have hz : vScale false r.v = vZero := by funext i; rfl
        rw [hz]
        exact inSpan_zero linXorMod zs
      · exact inSpan_vScale zs _ (hm _ hv he)
  obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
  have h32 := invertible_mat4_imDim_32 hab hba zs (by
    intro i
    rw [← hsel]
    apply inSpan_mono linXorMod ys
    · intro a ha
      by_cases he : a = k
      · simpa [he] using hks
      · exact inSpan_mem linXorMod zs (List.mem_filter.mpr ⟨ha, by simpa using he⟩)
    · exact selected_iota rs f ys hy i)
  omega

/-- Below forty products, a full operand cover cannot attain incidence equality. -/
theorem cover (ws : List (LinVec × LinVec)) (ks : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hp : ws.length < 40) : 121 ≤ ks.length + 2 * ws.length := by
  apply Classical.byContradiction
  intro hlt
  obtain ⟨rs, hm, he⟩ := expansion_exists ws hspan
  have hlen : rs.length = ws.length := by rw [← hm, List.length_map]
  let ds := keys (ends rs)
  have hds : ∀ r ∈ rs, r.u ∈ ds ∧ r.v ∈ ds := by
    intro r hr
    constructor <;> apply (mem_keys _ _).mpr <;> apply List.mem_flatMap.mpr
    · exact ⟨r, hr, by simp⟩
    · exact ⟨r, hr, by simp⟩
  have hinc := incidence charBit single pair rs Row.u Row.v Row.tag ds hds (selected_rank rs he)
  obtain ⟨k, hkm, hone⟩ := leaf_exists rs (by change rs.length < ds.length; omega)
  obtain ⟨r, hr, hside⟩ := List.mem_flatMap.mp hkm
  have hs : r.u = k ∨ r.v = k := by simpa [eq_comm] using hside
  have hkr : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks := by
    intro r hr
    apply hk (r.u, r.v)
    rw [← hm]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have ht : ks.length + 2 * rs.length ≤ 120 := by omega
  obtain ⟨f, hf⟩ := each_row_active charBit single pair rs Row.u Row.v Row.tag ks
    hkr (selected_rank rs he) ht r hr
  have htpos : 0 < r.tag.val := by
    by_cases hz : r.tag = 0
    · have hzero : ∀ f, charBit f 0 = false := by decide
      rw [hz, hzero] at hf
      contradiction
    · omega
  obtain ⟨a,b,c,ha,hb,hc,hat,hbt,hct,hinv⟩ := inverse_zero_triple r.tag htpos
  let v := if r.u = k then r.v else r.u
  have hd (f : Fin 16) (hf : 0 < f.val) (hft : charBit f r.tag = true) :
      dot v (applyForm (invForm f) k) = true :=
    leaf_pair rs _ r hr k hone f hf hft (he f)
      (active_exact charBit single pair rs Row.u Row.v Row.tag ks hkr (selected_rank rs he) ht f hf)
      (active_mem rs ks hkr f) hs
  have hz := hd c hc hct
  rw [← hinv, applyForm_add, dot_add, hd a ha hat, hd b hb hbt] at hz
  contradiction

end Matmul4x4.Proofs.StrictIncidence
