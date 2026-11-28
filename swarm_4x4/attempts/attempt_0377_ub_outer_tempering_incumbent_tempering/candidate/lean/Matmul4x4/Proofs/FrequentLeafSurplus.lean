import Matmul4x4.Proofs.StrictIncidence
import Matmul4x4.Proofs.FreshForms

namespace Matmul4x4.Proofs.FrequentLeafSurplus
open Pigeonhole Algebra CharacterRows CharacterCount CharacterIntersection InverseLeaf
open SaturatedLeafRows
open Classical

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

def LeafHit (size : Fin 16 → Nat) := ∀ e : Fin 16, 0 < e.val →
  ∃ (t : Fin 16) (u v : LinVec), charBit e t = true ∧ ∀ f : Fin 16, 0 < f.val →
    charBit f t = true → size f = 32 → pairing v (applyForm (invForm f) u) = true

def TripleSurplus (n : Nat) := ∀ size : Fin 16 → Nat, (∀ f : Fin 16, 0 < f.val → 32 ≤ size f) →
    LeafHit size → n ≤ sumList size (finList 16)

def ShortEven := ∀ ts : List (Fin 16), ts.length ≤ 2 → ∀ b,
  halfSum charBit b (fun f => b2n (ts.any (charBit f))) % 2 = 0

/-- At most 38 products force the shared (non-leaf) operand count below 32. -/
theorem shared_small (ws : List (LinVec × LinVec)) (rows : List Row)
    (he : rows.map (fun r => (r.u,r.v)) = ws)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hp : ws.length ≤ 38) : 2*rows.length < 32 + distinctCount rows Row.u Row.v := by
  classical
  obtain ⟨ks,hD,hks⟩ := distinct_cover rows Row.u Row.v
  have hmem : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks := by
    rw [← he]; intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact hks r hr
  have ht := FreshForms.frequent_operand_cover ws ks [] hspan hmem (by simp) (by simp)
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at ht
  have hs := StrictIncidence.strict_cover ws ks hspan hmem (by omega)
  have hlen : rows.length = ws.length := by rw [← he,List.length_map]
  omega

/-- Sufficient scalar condition for the non-leaf endpoint cover to have size below 32. -/
def Visible (products frequent : Nat) : Prop := products ≤ 38 ∨
  4*products < 32 + (120+frequent+(frequent+3)/4) + 2*frequent

theorem frequent_shared_small (ws : List (LinVec × LinVec)) (rows : List Row) (freq : List LinVec)
    (he : rows.map (fun r => (r.u,r.v)) = ws)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (nd : freq.Nodup)
    (hf : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1=e ∨ w.2=e))).length)
    (hv : Visible ws.length freq.length) :
    2*rows.length < 32 + distinctCount rows Row.u Row.v + 2*freq.length := by
  rcases hv with hp|hq
  · have := shared_small ws rows he hspan hp; omega
  · obtain ⟨ks,hD,hks⟩ := distinct_cover rows Row.u Row.v
    have hmem : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks := by
      rw [← he]; intro w hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      exact hks r hr
    have ht := FreshForms.frequent_operand_cover ws ks freq hspan hmem nd hf
    have hlen : rows.length = ws.length := by rw [← he,List.length_map]
    omega

/-- Transfer a character-wise inverse-triple surplus to the same cover used
for the independent frequency charge. -/
theorem physical_data
    (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hnd : freq.Nodup)
    (hfreq : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length)
    (hp : Visible ws.length freq.length) : ∃ size : Fin 16 → Nat,
      (∀ f : Fin 16, 0 < f.val → 32 ≤ size f) ∧ LeafHit size ∧
      sumList size (finList 16) + 5*freq.length ≤ 4*ks.length + 8*ws.length ∧
      (ShortEven → sumList size (finList 16) + 5*freq.length = 4*ks.length + 8*ws.length →
        ∀ b, halfSum charBit b size % 2 = 0) := by
  classical
  obtain ⟨rows, hm, he⟩ := expansion_exists ws hspan
  have hlen : rows.length = ws.length := by rw [← hm, List.length_map]
  have hh (r : Row) (hr : r ∈ rows) : r.u ∈ ks ∧ r.v ∈ ks := by
    apply hk (r.u,r.v); rw [← hm]; exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have full (f : Fin 16) (hf : 0 < f.val) (ys : List LinVec)
      (hy : ∀ s ∈ rows, charBit f s.tag = true → s.u ∈ ys ∧ s.v ∈ ys) : 32 ≤ ys.length := by
    obtain ⟨_, hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [← he]; exact selected_iota f rows ys hy i
  let active (f : Fin 16) := activeKeys charBit f ks (occ rows Row.u Row.v Row.tag)
  have cover (f : Fin 16) (s : Row) (hs : s ∈ rows) (hb : charBit f s.tag = true) :
      s.u ∈ active f ∧ s.v ∈ active f := by
    exact ⟨mem_activeKeys charBit f ks _ _ s.tag (hh s hs).1
                (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)) hb,
             mem_activeKeys charBit f ks _ _ s.tag (hh s hs).2
                (List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)) hb⟩
  have hfreq' (k) (h : k ∈ freq) : 4 ≤ (rows.filter (fun r => decide (r.u = k ∨ r.v = k))).length := by
    have hh' := hfreq k h
    rw [← hm] at hh'
    simpa [List.filter_map,Function.comp_def] using hh'
  refine ⟨fun f => (active f).length, (fun f hf => full f hf (active f) (cover f)), ?_, ?_⟩
  ·
    intro e he'
    obtain ⟨k,r,pre,post,hbit,hsplit,orient,other⟩ := active_leaf_frequent charBit rows Row.u Row.v
      Row.tag full e he' freq hnd hfreq' (frequent_shared_small ws rows freq hm hspan hnd hfreq hp)
    have mem : r ∈ rows := by rw [hsplit]; exact List.mem_append_right _ (List.Mem.head _)
    have uniq (s : Row) (hs : s ∈ rows) : s = r ∨ (s.u ≠ k ∧ s.v ≠ k) := by
      rw [hsplit] at hs
      rcases List.mem_append.mp hs with h|h
      · exact Or.inr (other s (List.mem_append_left _ h))
      · rcases List.mem_cons.mp h with h|h
        · exact Or.inl h
        · exact Or.inr (other s (List.mem_append_right _ h))
    have side (v : LinVec) (hmem : r.u = k ∨ r.v = k)
        (hn : ∀ s ∈ rows, (s.u = k → s.v = v) ∧ (s.v = k → s.u = v)) :
        ∀ f : Fin 16, 0 < f.val → charBit f r.tag = true → (active f).length = 32 →
          pairing v (applyForm (invForm f) k) = true := by
      intro f hf hb hsz
      have hka : k ∈ active f := hmem.elim (fun h => h ▸ (cover f r mem hb).1)
        (fun h => h ▸ (cover f r mem hb).2)
      apply pairing_of_leaf f hf rows (active f) k v _ hka hsz (cover f) hn (he f)
      rw [he, ← form_eq]; exact apply_inverse f hf k
    rcases orient with ⟨hu,hv⟩|⟨hv,hu⟩
    · refine ⟨r.tag,k,r.v,hbit,side r.v (Or.inl hu) ?_⟩
      intro s hs; rcases uniq s hs with rfl|⟨l,r⟩
      · exact ⟨fun _ => rfl, fun h => (hv h).elim⟩
      · exact ⟨fun h => (l h).elim, fun h => (r h).elim⟩
    · refine ⟨r.tag,k,r.u,hbit,side r.u (Or.inr hv) ?_⟩
      intro s hs; rcases uniq s hs with rfl|⟨l,r⟩
      · exact ⟨fun h => (hu h).elim, fun _ => rfl⟩
      · exact ⟨fun h => (l h).elim, fun h => (r h).elim⟩
  · have h0 : ∀ a : Fin 16, charBit 0 a = false := by decide
    constructor
    · have h := activeKeys_frequent_bound charBit singleCount doubleCount h0 rows Row.u Row.v
        Row.tag ks hh freq hnd hfreq'
      change sumList (fun f => (active f).length) (finList 16) + 5*freq.length ≤ _ at h
      omega
    · intro short tight b
      have dense : ∀ b, halfSum charBit b (fun f => if f = 0 then 0 else 1) % 2 = 0 := by decide
      apply activeKeys_frequent_even charBit singleCount doubleCount h0 rows Row.u Row.v
        Row.tag ks hh freq hnd hfreq' short dense _ b
      change sumList (fun f => (active f).length) (finList 16) + 5*freq.length = _
      omega

theorem frequent_cover (n : Nat) (htr : TripleSurplus n)
    (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hnd : freq.Nodup)
    (hfreq : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length)
    (hp : Visible ws.length freq.length) : n + 5*freq.length ≤ 4*ks.length + 8*ws.length := by
  obtain ⟨size,hpos,hit,hbound,_⟩ := physical_data ws ks freq hspan hk hnd hfreq hp
  have hs := htr size hpos hit
  omega

def TripleSurplusParity := ∀ size : Fin 16 → Nat, (∀ f : Fin 16, 0 < f.val → 32 ≤ size f) →
  LeafHit size → (sumList size (finList 16) = 484 → ∀ b, halfSum charBit b size % 2 = 0) →
  485 ≤ sumList size (finList 16)

theorem frequent_cover_five (short : ShortEven) (htr : TripleSurplusParity)
    (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hnd : freq.Nodup)
    (hfreq : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length)
    (hp : Visible ws.length freq.length) : 485 + 5*freq.length ≤ 4*ks.length + 8*ws.length := by
  obtain ⟨size,hpos,hit,hbudget,even⟩ := physical_data ws ks freq hspan hk hnd hfreq hp
  apply Classical.byContradiction; intro hn
  have h5 := htr size hpos hit (fun h => even short (by omega))
  omega

end Matmul4x4.Proofs.FrequentLeafSurplus
