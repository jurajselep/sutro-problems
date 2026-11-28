import Matmul4x4.Proofs.CreationCluster

namespace Matmul4x4.Proofs.CharacterRows

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra

/-- An essential wedge and its four coefficients in the selected output masks. -/
structure Row where
  u : LinVec
  v : LinVec
  tag : Fin 16

private def digit (x d : Nat) : Bool := (x / d) % 2 == 1

private def dotBits (f : Fin 16) (a b c d : Bool) : Bool :=
  bxor (bxor (digit f.val 1 && a) (digit f.val 2 && b))
       (bxor (digit f.val 4 && c) (digit f.val 8 && d))

/-- The binary dot product on four-bit masks. -/
def charBit (f tag : Fin 16) : Bool :=
  dotBits f (digit tag.val 1) (digit tag.val 2) (digit tag.val 4) (digit tag.val 8)

private def pack (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat,
   by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

private theorem charBit_pack (f : Fin 16) (a b c d : Bool) :
    charBit f (pack a b c d) = dotBits f a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def low (a : Nat) : Bool := a % 2 == 1

private def rowsOf : List (LinVec × LinVec) → Nat → Nat → Nat → Nat → List Row
  | [], _, _, _, _ => []
  | (u,v)::ws, a,b,c,d =>
    ⟨u,v,pack (low a) (low b) (low c) (low d)⟩ ::
      rowsOf ws (a/2) (b/2) (c/2) (d/2)

private theorem rowsOf_map (ws : List (LinVec × LinVec)) (a b c d : Nat) :
    (rowsOf ws a b c d).map (fun r => (r.u,r.v)) = ws := by
  induction ws generalizing a b c d with
  | nil => rfl
  | cons w ws ih => simp [rowsOf, ih]

private def select (bit : Bool) (n : Nat) := if bit then n else 0

private def mix (n : Nat) (f : Fin 16) (a b c d : Nat) : Nat :=
  maskXor n (maskXor n (select (digit f.val 1) a) (select (digit f.val 2) b))
            (maskXor n (select (digit f.val 4) c) (select (digit f.val 8) d))

private theorem xor_low (n x y : Nat) :
    low (maskXor (n+1) x y) = bxor (low x) (low y) := by
  unfold low
  simp only [maskXor]
  cases bxor (x % 2 == 1) (y % 2 == 1)
  · simp
  · have h : (1 + 2 * maskXor n (x/2) (y/2)) % 2 = 1 := by omega
    simp [h]

private theorem xor_rest (n x y : Nat) :
    maskXor (n+1) x y / 2 = maskXor n (x/2) (y/2) := by
  simp only [maskXor]
  cases bxor (x % 2 == 1) (y % 2 == 1)
  · change (0 + 2 * _) / 2 = _; omega
  · change (1 + 2 * _) / 2 = _; omega

private theorem select_low (bit : Bool) (n : Nat) :
    low (select bit n) = (bit && low n) := by
  cases bit <;> rfl

private theorem select_rest (bit : Bool) (n : Nat) :
    select bit n / 2 = select bit (n/2) := by
  cases bit <;> simp [select]

private theorem mix_low (n : Nat) (f : Fin 16) (a b c d : Nat) :
    low (mix (n+1) f a b c d) = charBit f (pack (low a) (low b) (low c) (low d)) := by
  simp only [charBit_pack, mix, xor_low, select_low, dotBits]

private theorem mix_rest (n : Nat) (f : Fin 16) (a b c d : Nat) :
    mix (n+1) f a b c d / 2 = mix n f (a/2) (b/2) (c/2) (d/2) := by
  simp only [mix, xor_rest, select_rest]

private theorem span_rows (ws : List (LinVec × LinVec)) (a b c d : Nat)
    (f : Fin 16) (ks : List LinVec)
    (hks : ∀ r ∈ rowsOf ws a b c d, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks)
    (i : Fin 32) :
    InSpan linXorMod ks (iota (comb quadXorMod (ws.map (fun w => wedge w.1 w.2))
      (mix ws.length f a b c d)) i) := by
  induction ws generalizing a b c d with
  | nil => exact inSpan_zero linXorMod ks
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    have htail := ih (a/2) (b/2) (c/2) (d/2)
      (fun r hr => hks r (List.Mem.tail _ hr))
    simp only [List.map_cons, List.length_cons, comb, mix_rest]
    by_cases hb : (mix (ws.length + 1) f a b c d % 2 == 1) = true
    · rw [ite_eq_left hb]
      have hhead := hks _ (List.Mem.head _) ((mix_low ws.length f a b c d).symm.trans hb)
      change InSpan linXorMod ks (vAdd (iota (wedge u v) i) _)
      apply inSpan_add linXorMod ks _ htail
      rw [iota_wedge]
      exact inSpan_add linXorMod ks
        (inSpan_vScale ks _ (inSpan_mem linXorMod ks hhead.2))
        (inSpan_vScale ks _ (inSpan_mem linXorMod ks hhead.1))
    · rw [ite_eq_right hb]
      exact htail


/-- Sum of the wedges retained by a character. -/
def selected (f : Fin 16) : List Row → QuadForm
  | [] => qZero
  | r :: rs => if charBit f r.tag then qAdd (wedge r.u r.v) (selected f rs) else selected f rs

private theorem selected_rows (ws : List (LinVec × LinVec)) (f : Fin 16) (a b c d : Nat) :
    selected f (rowsOf ws a b c d) =
      comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) (mix ws.length f a b c d) := by
  induction ws generalizing a b c d with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    have hlow : (mix (ws.length+1) f a b c d % 2 == 1) =
        charBit f (pack (low a) (low b) (low c) (low d)) := mix_low _ _ _ _ _ _
    simp only [selected, rowsOf, List.map_cons, List.length_cons, comb, mix_rest, ← ih, ← hlow]
    split <;> rfl

/-- Every nonzero character selects wedges whose operands span all 32 input coordinates. -/
theorem expansion_exists (ws : List (LinVec × LinVec))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    ∃ rows : List Row, rows.map (fun r => (r.u,r.v)) = ws ∧
      ∀ f : Fin 16, selected f rows = omegaMat4 (f16Mat f) := by
  let gForms := ws.map (fun w => wedge w.1 w.2)
  have homega_span : ∀ A : Fin 4 → Fin 4 → Bool, InSpan quadXorMod gForms (omegaMat4 A) := by
    intro A; unfold omegaMat4
    suffices ∀ ls : List (Fin 16),
        InSpan quadXorMod gForms (ls.foldr (fun idx acc =>
          qAdd (qScale (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
                       (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) by
      exact this (finList 16)
    intro ls
    induction ls with
    | nil => exact inSpan_zero quadXorMod gForms
    | cons idx rest ih =>
      simp only [List.foldr_cons]
      apply inSpan_add quadXorMod gForms _ ih
      cases A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
      · have hz : qScale false (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) = qZero := by
          funext a b; rfl
        rw [hz]; exact inSpan_zero quadXorMod gForms
      · have h1 : qScale true (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
                  cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ := by
          funext a b; simp [qScale]
        rw [h1]; exact hspan _ _
  obtain ⟨m0, _, hm0⟩ := homega_span idMat4
  obtain ⟨m1, _, hm1⟩ := homega_span compP1
  obtain ⟨m2, _, hm2⟩ := homega_span compP2
  obtain ⟨m3, _, hm3⟩ := homega_span compP3
  refine ⟨rowsOf ws m0 m1 m2 m3, rowsOf_map _ _ _ _ _, ?_⟩
  intro f
  have hsel (b : Bool) (m : Nat) (Q : QuadForm) (hQ : comb quadXorMod gForms m = Q) :
      comb quadXorMod gForms (select b m) = qScale b Q := by
    cases b
    · simp [select, comb_zero]; funext x y; rfl
    · simp [select, hQ]; funext x y; simp [qScale]
  have hcomb : comb quadXorMod gForms (mix gForms.length f m0 m1 m2 m3) = omegaMat4 (f16Mat f) := by
    unfold mix
    rw [comb_maskXor, comb_maskXor, comb_maskXor,
      hsel _ _ _ hm0, hsel _ _ _ hm1, hsel _ _ _ hm2, hsel _ _ _ hm3]
    simpa only [digit, Nat.div_one, quadXorMod] using (omegaMat4_f16_decomp f).symm

  exact (selected_rows ws f m0 m1 m2 m3).trans (by simpa [gForms] using hcomb)

/-- Every nonzero character selects wedges whose operands span all 32 input coordinates. -/
theorem rows_exist (ws : List (LinVec × LinVec))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    ∃ rows : List Row, rows.map (fun r => (r.u,r.v)) = ws ∧
      ∀ f : Fin 16, 0 < f.val → ∀ ks : List LinVec,
        (∀ r ∈ rows, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks) → 32 ≤ ks.length := by
  let gForms := ws.map (fun w => wedge w.1 w.2)
  have homega_span : ∀ A : Fin 4 → Fin 4 → Bool, InSpan quadXorMod gForms (omegaMat4 A) := by
    intro A; unfold omegaMat4
    suffices ∀ ls : List (Fin 16),
        InSpan quadXorMod gForms (ls.foldr (fun idx acc =>
          qAdd (qScale (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
                       (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) by
      exact this (finList 16)
    intro ls
    induction ls with
    | nil => exact inSpan_zero quadXorMod gForms
    | cons idx rest ih =>
      simp only [List.foldr_cons]
      apply inSpan_add quadXorMod gForms _ ih
      cases A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
      · have hz : qScale false (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) = qZero := by
          funext a b; rfl
        rw [hz]; exact inSpan_zero quadXorMod gForms
      · have h1 : qScale true (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
                  cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ := by
          funext a b; simp [qScale]
        rw [h1]; exact hspan _ _
  obtain ⟨m0, _, hm0⟩ := homega_span idMat4
  obtain ⟨m1, _, hm1⟩ := homega_span compP1
  obtain ⟨m2, _, hm2⟩ := homega_span compP2
  obtain ⟨m3, _, hm3⟩ := homega_span compP3
  refine ⟨rowsOf ws m0 m1 m2 m3, rowsOf_map _ _ _ _ _, ?_⟩
  intro f hf ks hks
  have hsel (b : Bool) (m : Nat) (Q : QuadForm) (hQ : comb quadXorMod gForms m = Q) :
      comb quadXorMod gForms (select b m) = qScale b Q := by
    cases b
    · simp [select, comb_zero]; funext x y; rfl
    · simp [select, hQ]; funext x y; simp [qScale]
  have hcomb : comb quadXorMod gForms (mix gForms.length f m0 m1 m2 m3) = omegaMat4 (f16Mat f) := by
    unfold mix
    rw [comb_maskXor, comb_maskXor, comb_maskXor,
      hsel _ _ _ hm0, hsel _ _ _ hm1, hsel _ _ _ hm2, hsel _ _ _ hm3]
    simpa only [digit, Nat.div_one, quadXorMod] using (omegaMat4_f16_decomp f).symm
  have hs := span_rows ws m0 m1 m2 m3 f ks hks
  have hlen : gForms.length = ws.length := List.length_map _
  rw [hlen] at hcomb
  change ∀ i, InSpan linXorMod ks (iota (comb quadXorMod gForms (mix ws.length f m0 m1 m2 m3)) i) at hs
  rw [hcomb] at hs
  obtain ⟨_, hab, hba⟩ := f16Mat_invertible f hf
  exact invertible_mat4_imDim_32 hab hba ks hs


end Matmul4x4.Proofs.CharacterRows
