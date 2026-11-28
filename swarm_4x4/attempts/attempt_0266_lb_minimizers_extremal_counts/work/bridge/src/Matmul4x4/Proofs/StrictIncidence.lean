import Matmul4x4.Proofs.InverseLeaf
import Matmul4x4.Proofs.LeafCharacterInverses
import Matmul4x4.Proofs.SaturatedLeafRows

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

/-- Strict incidence needs only the common expansions on the field pencil. -/
theorem strict_tagged_cover (rows : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rows = omegaMat4 (f16Mat f))
    (hk : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks)
    (hmore : rows.length < ks.length) : 120 < ks.length + 2 * rows.length := by
  classical
  apply Classical.byContradiction
  intro hn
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

/-- For a spanning product list with more covering directions than product
slots, equality in the 120-character incidence inequality is impossible. -/
theorem strict_cover (ws : List (LinVec × LinVec)) (ks : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hcov : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hmore : ws.length < ks.length) : 120 < ks.length + 2 * ws.length := by
  obtain ⟨rows, hm, he⟩ := expansion_exists ws hspan
  have hlen : rows.length = ws.length := by rw [← hm, List.length_map]
  rw [← hlen]
  apply strict_tagged_cover rows ks he _ (by omega)
  intro r hr
  apply hcov (r.u,r.v)
  rw [← hm]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

end Matmul4x4.Proofs.StrictIncidence
