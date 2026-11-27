import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.ExtensionRank

open Matmul4x4.Spec Pigeonhole Algebra SpaceTime FourUse TierDecomp

/-- Coefficients in the polynomial basis of GF(2)[X]/(X²+X+1). -/
abbrev F4 := Bool × Bool

def add (a b : F4) : F4 := (a.1 ^^ b.1, a.2 ^^ b.2)

def mul (a b : F4) : F4 :=
  (((a.1 && b.1) ^^ (a.2 && b.2)),
   ((a.1 && b.2) ^^ (a.2 && b.1)) ^^ (a.2 && b.2))

def target (coeff : Fin 4 → Fin 4 → F4) (i j : Fin 32) : F4 :=
  (omegaMat4 (fun a b => (coeff a b).1) i j,
   omegaMat4 (fun a b => (coeff a b).2) i j)

/-- The unique output coefficient in a target entry, if the inner indices agree. -/
def entryIndex (a b : Fin 32) : Option (Fin 4 × Fin 4) :=
  if a.val < 16 ∧ 16 ≤ b.val ∧ a.val % 4 = (b.val - 16) / 4 then
    some (Fin.ofNat 4 (a.val / 4), Fin.ofNat 4 (b.val % 4))
  else if b.val < 16 ∧ 16 ≤ a.val ∧ b.val % 4 = (a.val - 16) / 4 then
    some (Fin.ofNat 4 (b.val / 4), Fin.ofNat 4 (a.val % 4))
  else none

set_option maxRecDepth 65536 in
set_option maxHeartbeats 19000000 in
private theorem output_entry (a b : Fin 32) (i j : Fin 4) :
    cOut i j a b = (entryIndex a b == some (i,j)) := by
  have h : (finList 32).all (fun a => (finList 32).all (fun b =>
    (finList 4).all (fun i => (finList 4).all (fun j =>
      cOut i j a b == (entryIndex a b == some (i,j)))))) = true := by decide
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ (forall_fin_of_all _ h a) b) i) j)

private theorem folded_entry (A : Fin 4 → Fin 4 → Bool) (entry : Option (Fin 4 × Fin 4)) :
    (finList 16).foldr (fun idx acc =>
      bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
        (entry == some (⟨idx.val / 4, by omega⟩, ⟨idx.val % 4, by omega⟩))) acc) false =
      (entry.map (fun ij => A ij.1 ij.2)).getD false := by
  rcases entry with _ | ⟨i, j⟩
  · have hn (k : Fin 16) :
        ((none : Option (Fin 4 × Fin 4)) == some (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)) = false := rfl
    simp only [hn, Bool.and_false, Option.map_none, Option.getD_none]
    generalize finList 16 = xs
    induction xs with
    | nil => rfl
    | cons _ _ ih =>
      simp only [false_bxor] at ih
      simpa only [List.foldr_cons, false_bxor] using ih
  · have hm (k : Fin 16) :
        (some (i,j) == some (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)) =
          (i.val == k.val / 4 && j.val == k.val % 4) := rfl
    simp only [hm, Option.map_some, Option.getD_some]
    dsimp only [finList, List.map, Fin.succ, List.foldr]
    revert i; apply fin4_cases <;> (revert j; apply fin4_cases) <;>
      simp [bxor_false, false_bxor]

private theorem omega_entry (A : Fin 4 → Fin 4 → Bool) (a b : Fin 32) :
    omegaMat4 A a b = ((entryIndex a b).map (fun ij => A ij.1 ij.2)).getD false := by
  unfold omegaMat4
  have hf (ls : List (Fin 16)) :
      (ls.foldr (fun idx acc =>
        qAdd (qScale (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
          (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) a b =
      ls.foldr (fun idx acc =>
        bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
          (entryIndex a b == some (⟨idx.val / 4, by omega⟩, ⟨idx.val % 4, by omega⟩))) acc)
        false := by
    induction ls with
    | nil => rfl
    | cons idx rest ih => simp only [List.foldr_cons, qAdd, qScale, output_entry, ih]
  rw [hf, folded_entry]

theorem target_entry (coeff : Fin 4 → Fin 4 → F4) (a b : Fin 32) :
    target coeff a b = ((entryIndex a b).map (fun ij => coeff ij.1 ij.2)).getD (false, false) := by
  simp only [target, omega_entry]
  cases entryIndex a b <;> rfl

private def rowBlock (a : Fin 32) : Bool × Fin 4 :=
  if a.val < 16 then (false, Fin.ofNat 4 (a.val % 4))
  else (true, Fin.ofNat 4 ((a.val - 16) / 4))

private def rowScale (u v : Fin 4 → F4) (a : Fin 32) : F4 :=
  if a.val < 16 then u (Fin.ofNat 4 (a.val / 4)) else v (Fin.ofNat 4 (a.val % 4))

private theorem mul_comm (a b : F4) : mul a b = mul b a := by
  obtain ⟨a₀,a₁⟩ := a
  obtain ⟨b₀,b₁⟩ := b
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> rfl

private theorem mul_zero (a : F4) : mul a (false, false) = (false, false) := by
  obtain ⟨a,b⟩ := a
  cases a <;> cases b <;> rfl

def basisRow (u v : Fin 4 → F4) (key : Bool × Fin 4) (b : Fin 32) : F4 :=
  if rowBlock b = (!key.1, key.2) then rowScale u v b else (false, false)

/-- Each rank-one target row is a multiple of its designated row among eight generators. -/
theorem rank_one_row (u v : Fin 4 → F4) (a b : Fin 32) :
    target (fun i j => mul (u i) (v j)) a b =
      mul (rowScale u v a) (basisRow u v (rowBlock a) b) := by
  rw [target_entry]
  have hb1 : a.val % 4 < 4 := by omega
  have hb2 : b.val % 4 < 4 := by omega
  by_cases ha : a.val < 16 <;> by_cases hb : b.val < 16
  · simp [entryIndex, rowScale, rowBlock, basisRow, ha, hb, mul_zero,
      show ¬16 ≤ a.val by omega, show ¬16 ≤ b.val by omega]
  · have hh : (b.val - 16) / 4 < 4 := by omega
    simp [entryIndex, rowScale, rowBlock, basisRow, ha, hb, Fin.ofNat,
      Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hh,
      show 16 ≤ b.val by omega]
    split <;> simp_all [mul_zero, eq_comm]
  · have hh : (a.val - 16) / 4 < 4 := by omega
    simp [entryIndex, rowScale, rowBlock, basisRow, ha, hb, Fin.ofNat,
      Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hh,
      show 16 ≤ a.val by omega]
    split
    · simp_all [mul_comm]
    · simp [mul_zero]
  · simp [entryIndex, rowScale, rowBlock, basisRow, ha, hb, mul_zero]

private def sample (i j : Fin 4) (key : Bool × Fin 4) : Fin 32 :=
  if key.1 then ⟨16 + 4 * key.2.val + j.val, by omega⟩
  else ⟨4 * i.val + key.2.val, by omega⟩

private theorem rowBlock_sample (i j : Fin 4) (key : Bool × Fin 4) :
    rowBlock (sample i j key) = key := by
  obtain ⟨side,k⟩ := key
  have hlo : 4 * i.val + k.val < 16 := by omega
  have hmod : (4 * i.val + k.val) % 4 = k.val := by omega
  have hdiv : (16 + 4 * k.val + j.val - 16) / 4 = k.val := by omega
  cases side <;> simp [rowBlock, sample, hlo, hmod, hdiv, Fin.ofNat,
    Nat.mod_eq_of_lt k.isLt, show ¬16 + 4*k.val + j.val < 16 by omega]

private theorem rowScale_sample (u v : Fin 4 → F4) (i j : Fin 4)
    (key : Bool × Fin 4) :
    rowScale u v (sample i j key) = if key.1 then v j else u i := by
  obtain ⟨side,k⟩ := key
  have hlo : 4 * i.val + k.val < 16 := by omega
  have hdiv : (4 * i.val + k.val) / 4 = i.val := by omega
  have hmod : (16 + 4 * k.val + j.val) % 4 = j.val := by omega
  cases side <;> simp [rowScale, sample, hlo, hmod, hdiv, Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt,
    show ¬16 + 4*k.val + j.val < 16 by omega]

private theorem mul_nonzero (a b : F4) (ha : a ≠ (false,false)) (hb : b ≠ (false,false)) :
    mul a b ≠ (false,false) := by
  obtain ⟨a₀,a₁⟩ := a
  obtain ⟨b₀,b₁⟩ := b
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> simp_all [mul] <;> decide

/-- Choosing one nonzero coordinate from each factor gives a nonzero diagonal
    minor with eight rows and columns after exchanging the sides of the columns. -/
theorem rank_one_minor (u v : Fin 4 → F4) (i j : Fin 4)
    (hi : u i ≠ (false,false)) (hj : v j ≠ (false,false)) :
    ∃ rows cols : (Bool × Fin 4) → Fin 32,
      Function.Injective rows ∧ Function.Injective cols ∧
      ∀ x y, (target (fun r c => mul (u r) (v c)) (rows x) (cols y) ≠ (false,false)) ↔
        x = y := by
  let flip (k : Bool × Fin 4) : Bool × Fin 4 := (!k.1,k.2)
  have flip_flip (k : Bool × Fin 4) : flip (flip k) = k := by simp [flip]
  refine ⟨sample i j, fun k => sample i j (flip k), ?_, ?_, ?_⟩
  · intro a b h
    simpa only [rowBlock_sample] using congrArg rowBlock h
  · intro a b h
    have h' : flip a = flip b := by
      simpa only [rowBlock_sample] using congrArg rowBlock h
    simpa only [flip_flip] using congrArg flip h'
  · intro a b
    rw [rank_one_row]
    unfold basisRow
    simp only [rowBlock_sample, rowScale_sample]
    change (mul (if a.1 then v j else u i)
      (if flip b = flip a then (if (flip b).1 then v j else u i) else (false,false)) ≠
        (false,false)) ↔ a = b
    by_cases h : a = b
    · subst b
      obtain ⟨side,k⟩ := a
      cases side
      · simpa [flip] using (mul_nonzero (u i) (v j) hi hj)
      · simpa [flip] using (mul_nonzero (v j) (u i) hj hi)
    · have hn : flip b ≠ flip a := by
        intro he
        apply h
        simpa only [flip_flip] using (congrArg flip he).symm
      simp [h, hn, mul_zero]

structure Row where
  u : LinVec
  v : LinVec
  weight : F4

private def tag (ws : List (LinVec × LinVec)) (m n : Nat) : List Row :=
  match ws with
  | [] => []
  | (u, v) :: rest => ⟨u, v, (m % 2 == 1, n % 2 == 1)⟩ :: tag rest (m / 2) (n / 2)

private theorem tag_operands (ws : List (LinVec × LinVec)) (m n : Nat) :
    (tag ws m n).map (fun r => (r.u, r.v)) = ws := by
  induction ws generalizing m n with
  | nil => rfl
  | cons w ws ih => simp [tag, ih]

def specialized (rows : List Row) (i j : Fin 32) : F4 :=
  rows.foldr (fun r acc => if wedge r.u r.v i j then add r.weight acc else acc)
    (false, false)

private theorem gate_add (a b c d e : Bool) :
    (if e then add (a, b) (c, d) else (c, d)) =
      (if a then bxor e c else c, if b then bxor e d else d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem specialize_tag (ws : List (LinVec × LinVec)) (m n : Nat) (i j : Fin 32) :
    specialized (tag ws m n) i j =
      (comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) m i j,
       comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) n i j) := by
  induction ws generalizing m n with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    simp only [tag, specialized, List.foldr_cons, List.map_cons, comb]
    change (if wedge u v i j then add _ (specialized (tag ws (m / 2) (n / 2)) i j)
      else specialized (tag ws (m / 2) (n / 2)) i j) = _
    rw [ih, gate_add]
    by_cases hm : (m % 2 == 1) = true <;> by_cases hn : (n % 2 == 1) = true <;>
      simp [hm, hn, quadXorMod, qAdd]

private theorem binary_target_span (ws : List (LinVec × LinVec))
    (hs : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (A : Fin 4 → Fin 4 → Bool) :
    InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (omegaMat4 A) := by
  unfold omegaMat4
  generalize finList 16 = indices
  induction indices with
  | nil => exact inSpan_zero quadXorMod _
  | cons idx rest ih =>
    simp only [List.foldr_cons]
    apply inSpan_add quadXorMod _ _ ih
    cases A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    · have hz : qScale false (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
          qZero := rfl
      rw [hz]
      exact inSpan_zero quadXorMod _
    · have h1 : qScale true (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
          cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ := rfl
      rw [h1]
      exact hs _ _

/-- On a valid trace the exact product list admits the prescribed GF(4) specialization. -/
theorem exact_specialization (p : Program) (hv : ValidMatmul4x4 p)
    (coeff : Fin 4 → Fin 4 → F4) :
    ∃ rows : List Row,
      rows.map (fun r => (r.u, r.v)) =
        collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ i j : Fin 32, specialized rows i j = target coeff i j := by
  obtain ⟨_, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  have hs := ExactProducts.spans_outputs p hr hc
  obtain ⟨m, _, hm⟩ := binary_target_span ws hs (fun a b => (coeff a b).1)
  obtain ⟨n, _, hn⟩ := binary_target_span ws hs (fun a b => (coeff a b).2)
  refine ⟨tag ws m n, tag_operands _ _ _, fun i j => ?_⟩
  rw [specialize_tag, hm, hn]
  rfl

end Matmul4x4.Proofs.ExtensionRank
