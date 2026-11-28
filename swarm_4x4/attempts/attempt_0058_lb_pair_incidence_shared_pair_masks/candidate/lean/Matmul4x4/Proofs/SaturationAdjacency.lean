import Matmul4x4.Proofs.PairSaturation

namespace Matmul4x4.Proofs.SaturationAdjacency

open Algebra CharacterRows CharacterCount FieldSpecialization FourUse PairSaturation Pigeonhole
open Matmul4x4.Spec
open Classical

private def xorSum {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x ^^^ acc) 0

private theorem xorSum_add {α : Type} (xs : List α) (f g : α → Nat) :
    xorSum xs (fun x => f x ^^^ g x) = xorSum xs f ^^^ xorSum xs g := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih =>
    change (f x ^^^ g x) ^^^ xorSum xs (fun y => f y ^^^ g y) =
      (f x ^^^ xorSum xs f) ^^^ (g x ^^^ xorSum xs g)
    rw [ih]
    ac_rfl

private theorem xorSum_zero {α : Type} (xs : List α) :
    xorSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [xorSum] using ih

private theorem xorSum_at {α : Type} (xs : List α) (hnd : NoDup xs) (a : α) (v : Nat) :
    xorSum xs (fun x => if x = a then v else 0) = if a ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := hnd
    change (if x = a then v else 0) ^^^
      xorSum xs (fun x => if x = a then v else 0) = _
    rw [ih hs]
    by_cases he : x = a
    · subst x
      simp [hx]
    · simp [he, Ne.symm he]

private noncomputable def directed (a b : LinVec) (w : Nat) (u v : LinVec) : Nat :=
  if u = a ∧ v = b then w else 0

private noncomputable def edge (w : Fin 16 → Nat) (r : Row) (u v : LinVec) : Nat :=
  directed r.u r.v (w r.tag) u v ^^^ directed r.v r.u (w r.tag) u v

/-- Entries of the weighted adjacency matrix. Rows of the exact product list
    contribute with multiplicity, so parallel edges are added in the field. -/
noncomputable def adjacency (w : Fin 16 → Nat) (rows : List Row) (u v : LinVec) : Nat :=
  xorSum rows (fun r => edge w r u v)

/-- Entrywise U A Uᵀ, where the columns of U are the distinct operand directions.
    Both matrix factors have binary entries, embedded in the extension field. -/
def pushForward (keys : List LinVec) (A : LinVec → LinVec → Nat) (i j : Fin 32) : Nat :=
  xorSum keys (fun u => xorSum keys (fun v => if u i && v j then A u v else 0))

private theorem pushForward_add (keys : List LinVec) (A B : LinVec → LinVec → Nat)
    (i j : Fin 32) :
    pushForward keys (fun u v => A u v ^^^ B u v) i j =
    pushForward keys A i j ^^^ pushForward keys B i j := by
  unfold pushForward
  have h (u v : LinVec) : (if u i && v j then A u v ^^^ B u v else 0) =
      (if u i && v j then A u v else 0) ^^^ (if u i && v j then B u v else 0) := by
    cases u i <;> cases v j <;> simp
  simp only [h, xorSum_add]

private theorem pushForward_directed (keys : List LinVec) (hnd : NoDup keys)
    {a b : LinVec} (ha : a ∈ keys) (hb : b ∈ keys) (w : Nat) (i j : Fin 32) :
    pushForward keys (directed a b w) i j = if a i && b j then w else 0 := by
  unfold pushForward
  have hs (u v : LinVec) : (if u i && v j then directed a b w u v else 0) =
      if v = b then (if u = a then (if a i && b j then w else 0) else 0) else 0 := by
    by_cases hu : u = a <;> by_cases hv : v = b <;> simp [directed, hu, hv]
  simp only [hs, xorSum_at keys hnd, ha, hb, ite_true]

private theorem pushForward_edge (keys : List LinVec) (hnd : NoDup keys)
    (w : Fin 16 → Nat) (r : Row) (hu : r.u ∈ keys) (hv : r.v ∈ keys) (i j : Fin 32) :
    pushForward keys (edge w r) i j = if wedge r.u r.v i j then w r.tag else 0 := by
  unfold edge
  rw [pushForward_add, pushForward_directed keys hnd hu hv,
    pushForward_directed keys hnd hv hu]
  unfold wedge
  rw [Bool.and_comm (r.u j) (r.v i)]
  cases (r.u i && r.v j) <;> cases (r.v i && r.u j) <;> simp [bxor]

/-- Expand each exact-list product wedge as two directed adjacency entries. -/
theorem pushForward_adjacency (keys : List LinVec) (hnd : NoDup keys)
    (rows : List Row) (hrows : ∀ r ∈ rows, r.u ∈ keys ∧ r.v ∈ keys)
    (w : Fin 16 → Nat) (i j : Fin 32) :
    pushForward keys (adjacency w rows) i j =
    xorSum rows (fun r => if wedge r.u r.v i j then w r.tag else 0) := by
  induction rows with
  | nil =>
    have h (u v : LinVec) : (if u i && v j then (0 : Nat) else 0) = 0 := by simp
    simp only [pushForward, adjacency, xorSum, List.foldr_nil, h]
    have hzero : ∀ xs : List LinVec, xs.foldr (fun _ (acc : Nat) => 0 ^^^ acc) 0 = 0 :=
      xorSum_zero
    rw [hzero keys, hzero keys]
  | cons r rows ih =>
    have hr := hrows r (List.Mem.head _)
    change pushForward keys (fun u v => edge w r u v ^^^ adjacency w rows u v) i j = _
    rw [pushForward_add, pushForward_edge keys hnd w r hr.1 hr.2,
      ih (fun r h => hrows r (List.Mem.tail _ h))]
    rfl

/-- The saturated exact list realizes the binary pencil and its specialized
    target through the very same direction-indexed adjacency construction. -/
theorem exact_saturated_adjacency (p : Program) (hv : ValidMatmul4x4 p) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    let keys := directions ws
    keys.length + 2 * ws.length = 120 →
    ∃ rows : List Row, rows.map (fun r => (r.u, r.v)) = ws ∧
      (∀ f i j, pushForward keys (adjacency (fun t => (charBit f t).toNat) rows) i j =
        (omegaMat4 (f16Mat f) i j).toNat) ∧
      (∀ i j, pushForward keys (adjacency weight rows) i j = factoredBlock i j) ∧
      (∀ f : Fin 16, 0 < f.val → (activeKeys charBit f keys (occurrences rows)).length = 32) ∧
      (∀ x ∈ keys,
        (∃ a : Fin 16, a ≠ 0 ∧ tags x (occurrences rows) = [a]) ∨
        (∃ a b : Fin 16, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ tags x (occurrences rows) = [a,b])) := by
  dsimp only
  intro hsat
  obtain ⟨rows, hm, hbinary, hweighted, hfull, hsize, htags⟩ := exact_saturated_rows p hv hsat
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  have hkeys : ∀ r ∈ rows, r.u ∈ directions ws ∧ r.v ∈ directions ws := by
    intro r hr
    have hp : (r.u, r.v) ∈ ws := by
      change rows.map (fun r => (r.u, r.v)) = ws at hm
      rw [← hm]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    exact operands_in_directions ws _ hp
  refine ⟨rows, hm, ?_, ?_, hsize, htags⟩
  · intro f i j
    rw [pushForward_adjacency _ (directions_nodup ws) _ hkeys, ← hbinary]
    clear hm hbinary hweighted hkeys hsat hfull hsize htags
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      change (if wedge r.u r.v i j then (charBit f r.tag).toNat else 0) ^^^
        xorSum rows (fun r => if wedge r.u r.v i j then (charBit f r.tag).toNat else 0) = _
      rw [ih]
      have he : selectedForm f (r :: rows) i j =
          if charBit f r.tag then bxor (wedge r.u r.v i j) (selectedForm f rows i j)
          else selectedForm f rows i j := by
        cases hb : charBit f r.tag <;> simp [selectedForm, hb, qAdd]
      rw [he]
      cases charBit f r.tag <;> cases wedge r.u r.v i j <;>
        cases selectedForm f rows i j <;> rfl
  · intro i j
    rw [pushForward_adjacency _ (directions_nodup ws) _ hkeys]
    exact hweighted i j

def nonzeroCharacters : List (Fin 16) :=
  (finList 16).filter (fun f => f != 0)

private theorem sumList_double {α : Type} (xs : List α) (f : α → Nat) :
    sumList (fun x => 2 * f x) xs = 2 * sumList f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    omega

/-- Sum the projection bound over all nonzero characters. The defect
    inequality is the sum of the component bounds, including inactive
    four- and six-cycles. -/
theorem products_le_35_of_rank_bounds (P D defect : Nat) (loss : Fin 16 → Nat)
    (hsat : D + 2 * P = 120)
    (hproj : ∀ f : Fin 16, f ≠ 0 → 56 + 2 * loss f ≤ D + defect)
    (hdefect : 30 * defect + 9 * D ≤ 18 * P + 4 * sumList loss nonzeroCharacters) :
    P ≤ 35 ∧ 85 ≤ P + D := by
  have hsum := sumList_le (fun f => 56 + 2 * loss f) (fun _ => D + defect)
    nonzeroCharacters (fun f hf => hproj f (by
      intro he
      subst f
      exact Bool.false_ne_true ((List.mem_filter.mp hf).2)))
  have hlen : nonzeroCharacters.length = 15 := by decide
  rw [sumList_add, sumList_const, sumList_double, sumList_const, hlen] at hsum
  omega

end Matmul4x4.Proofs.SaturationAdjacency
