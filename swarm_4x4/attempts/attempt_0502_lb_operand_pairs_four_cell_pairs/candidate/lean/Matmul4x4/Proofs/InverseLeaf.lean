import Matmul4x4.Proofs.LeafContraction

namespace Matmul4x4.Proofs.InverseLeaf

open Algebra Pigeonhole CharacterRows CharacterIntersection

def pairing (v x : LinVec) : Bool := parity (finList 32) (fun j => v j && x j)

theorem pairing_add (v x y : LinVec) :
    pairing v (vAdd x y) = bxor (pairing v x) (pairing v y) := by
  unfold pairing vAdd
  rw [← parity_xor]
  apply parity_congr
  intro j _
  cases v j <;> cases x j <;> cases y j <;> rfl

theorem selected_iota (f : Fin 16) (rows : List Row) (ks : List LinVec)
    (hc : ∀ r ∈ rows, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks)
    (i : Fin 32) : InSpan linXorMod ks (iota (selected f rows) i) := by
  induction rows with
  | nil => exact inSpan_zero linXorMod ks
  | cons r rows ih =>
    have ht := ih (fun s hs => hc s (List.Mem.tail _ hs))
    by_cases h : charBit f r.tag = true
    · rw [selected, if_pos h]
      change InSpan linXorMod ks (vAdd (iota (wedge r.u r.v) i) (iota (selected f rows) i))
      rw [iota_wedge]
      obtain ⟨hu,hv⟩ := hc r (List.Mem.head _) h
      exact inSpan_add linXorMod ks (inSpan_add linXorMod ks
        (inSpan_vScale _ _ (inSpan_mem _ _ hv)) (inSpan_vScale _ _ (inSpan_mem _ _ hu))) ht
    · rw [selected, if_neg h]
      exact ht

/-- On a full-rank character, dropping one of exactly 32 spanning endpoints
forces the coefficient of a leaf in its own inverse image to equal one. -/
theorem pairing_of_leaf (f : Fin 16) (hf : 0 < f.val) (rows : List Row)
    (ks : List LinVec) (u v x : LinVec) (hu : u ∈ ks) (h32 : ks.length = 32)
    (hc : ∀ r ∈ rows, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks)
    (hn : ∀ r ∈ rows, (r.u = u → r.v = v) ∧ (r.v = u → r.u = v))
    (hform : selected f rows = omegaMat4 (f16Mat f))
    (hinv : applyForm (selected f rows) x = u) : pairing v x = true := by
  classical
  cases hbit : pairing v x with
  | true => rfl
  | false =>
    let keep := ks.erase u
    have hlen : keep.length = 31 := by simp [keep, List.length_erase_of_mem hu, h32]
    have scaled (a b : LinVec) (ha : a ∈ ks) (hn' : a = u → b = v) :
        InSpan linXorMod keep (vScale (pairing b x) a) := by
      by_cases he : a = u
      · rw [hn' he, hbit]
        exact inSpan_zero linXorMod keep
      · exact inSpan_vScale _ _ (inSpan_mem _ _ ((List.mem_erase_of_ne he).2 ha))
    have hspan : InSpan linXorMod keep u := by
      rw [← hinv]
      apply apply_selected_span
      intro r hr hb
      rw [applyForm_wedge]
      exact inSpan_add linXorMod keep (scaled r.u r.v (hc _ hr hb).1 (hn _ hr).1)
        (scaled r.v r.u (hc _ hr hb).2 (hn _ hr).2)
    obtain ⟨_, hab,hba⟩ := f16Mat_invertible f hf
    have hfull := invertible_mat4_imDim_32 hab hba keep (fun i => by
      rw [← hform]
      apply inSpan_mono linXorMod ks _ (selected_iota f rows ks hc i)
      intro a ha
      by_cases he : a = u
      · simpa only [he] using hspan
      · exact inSpan_mem _ _ ((List.mem_erase_of_ne he).2 ha))
    omega

/-- Three active inverse forms adding to zero cannot all have leaf coefficient one. -/
theorem triple_contradiction (a b c : QuadForm) (u v : LinVec) (hs : qAdd a b = c)
    (ha : pairing v (applyForm a u) = true) (hb : pairing v (applyForm b u) = true)
    (hc : pairing v (applyForm c u) = true) : False := by
  rw [← hs, applyForm_add, pairing_add, ha, hb] at hc
  contradiction

end Matmul4x4.Proofs.InverseLeaf
