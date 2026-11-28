import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.UnopenedFlattening

open Algebra Pigeonhole

structure TaggedProduct where
  left : LinVec
  right : LinVec
  tag : Fin 16 → Bool

def restrict (U a : LinVec) : LinVec := fun u => U u && a u

/-- A column fixes one unopened coordinate and one output coordinate. -/
def column (p : TaggedProduct) (u : Fin 32) (c : Fin 16) : LinVec :=
  vScale (p.tag c) (wedge p.left p.right u)

def generators (U : LinVec) (p : TaggedProduct) : List LinVec :=
  letI : DecidableEq LinVec := fun a b => decidable_of_iff (∀ i, a i = b i) funext_iff.symm
  if restrict U p.left = vZero then
    if restrict U p.right = vZero then [] else [p.left]
  else if restrict U p.right = vZero then [p.right]
  else if restrict U p.left = restrict U p.right then [vAdd p.left p.right]
  else [p.left, p.right]

def totalColumn (ps : List TaggedProduct) (u : Fin 32) (c : Fin 16) : LinVec :=
  ps.foldr (fun p acc => vAdd (column p u c) acc) vZero

private theorem local_span (U : LinVec) (p : TaggedProduct) (u : Fin 32)
    (c : Fin 16) (hu : U u = true) :
    InSpan linXorMod (generators U p) (column p u c) := by
  unfold generators
  have hbit (a : LinVec) : restrict U a u = a u := by simp [restrict, hu]
  have hz (a : LinVec) (h : restrict U a = vZero) : a u = false := by
    simpa only [hbit, vZero] using congrFun h u
  apply inSpan_vScale
  by_cases hl : restrict U p.left = vZero
  · by_cases hr : restrict U p.right = vZero
    · rw [ite_eq_left hl, ite_eq_left hr]
      have he : wedge p.left p.right u = vZero := by
        funext j; simp [wedge, hz _ hl, hz _ hr, vZero, false_bxor]
      rw [he]
      exact inSpan_zero linXorMod []
    · rw [ite_eq_left hl, ite_eq_right hr]
      have he : wedge p.left p.right u = vScale (p.right u) p.left := by
        funext j; simp [wedge, hz _ hl, vScale, Bool.and_comm, false_bxor]
      rw [he]
      exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp))
  · rw [ite_eq_right hl]
    by_cases hr : restrict U p.right = vZero
    · rw [ite_eq_left hr]
      have he : wedge p.left p.right u = vScale (p.left u) p.right := by
        funext j; simp [wedge, hz _ hr, vScale, bxor_false]
      rw [he]
      exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp))
    · rw [ite_eq_right hr]
      by_cases he : restrict U p.left = restrict U p.right
      · rw [ite_eq_left he]
        have hb : p.left u = p.right u := by simpa only [hbit] using congrFun he u
        have eq : wedge p.left p.right u = vScale (p.right u) (vAdd p.left p.right) := by
          funext j
          cases h : p.right u <;> simp [wedge, hb, h, vScale, vAdd, bxor_comm, false_bxor]
        rw [eq]
        exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp))
      · rw [ite_eq_right he]
        have eq : wedge p.left p.right u =
            vAdd (vScale (p.left u) p.right) (vScale (p.right u) p.left) := by
          funext j
          simp [wedge, vAdd, vScale, Bool.and_comm]
        rw [eq]
        exact inSpan_add linXorMod _
          (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
          (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))

theorem total_span (U : LinVec) (ps : List TaggedProduct) (u : Fin 32)
    (c : Fin 16) (hu : U u = true) :
    InSpan linXorMod (ps.flatMap (generators U)) (totalColumn ps u c) := by
  induction ps with
  | nil => exact inSpan_zero linXorMod []
  | cons p ps ih =>
    change InSpan linXorMod (generators U p ++ ps.flatMap (generators U))
      (vAdd (column p u c) (totalColumn ps u c))
    apply inSpan_add linXorMod
    · exact inSpan_mono linXorMod _ (fun v hv => inSpan_mem linXorMod _ (by simp [hv]))
        (local_span U p u c hu)
    · exact inSpan_mono linXorMod _ (fun v hv => inSpan_mem linXorMod _ (by simp [hv])) ih

private theorem unit_quota {n : Nat} (gs : List LinVec) (row : Fin n → Fin 32)
    (hinj : ∀ i j, row i = row j → i = j)
    (hcol : ∀ i, InSpan linXorMod gs (unitVec (row i))) : n ≤ gs.length := by
  let vs := (finList n).map fun i => unitVec (row i)
  have hlen : vs.length = n := by simp [vs, length_finList]
  let point (j : Nat) : Fin 32 := if h : j < n then row ⟨j, h⟩ else 0
  rw [← hlen]
  apply pivots_le_length linXorMod _ vs (fun j v => v (point j))
  · intro j; rfl
  · intro j x y; rfl
  · intro i j hi hj
    rw [hlen] at hi hj
    change nthDef vZero vs i (point j) = _
    rw [nthDef_finList_map vZero (fun k => unitVec (row k)) ⟨i, hi⟩]
    simp only [point, dite_eq_left hj, unitVec]
    by_cases he : i = j
    · subst j; simp
    · have hne : row ⟨j, hj⟩ ≠ row ⟨i, hi⟩ :=
        fun h => he (congrArg Fin.val (hinj _ _ h).symm)
      rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr he]
  · intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact hcol i

/-- Distinct singleton target columns consume the sum of the local ranks.
The hypothesis supplies their coordinates and the already extracted product tags. -/
theorem singleton_quota {n : Nat} (U : LinVec) (ps : List TaggedProduct)
    (u row : Fin n → Fin 32) (out : Fin n → Fin 16)
    (hu : ∀ i, U (u i) = true)
    (hinj : ∀ i j, row i = row j → i = j)
    (hcol : ∀ i, totalColumn ps (u i) (out i) = unitVec (row i)) :
    n ≤ (ps.flatMap (generators U)).length := by
  apply unit_quota _ row hinj
  intro i
  rw [← hcol i]
  exact total_span U ps (u i) (out i) (hu i)

def touching (U : LinVec) (ps : List TaggedProduct) : Nat :=
  (ps.filter fun p => !(generators U p).isEmpty).length

def double (U : LinVec) (ps : List TaggedProduct) : Nat :=
  (ps.filter fun p => (generators U p).length == 2).length

private theorem generators_length (U : LinVec) (p : TaggedProduct) :
    (generators U p).length ≤ 2 := by
  unfold generators
  by_cases hl : restrict U p.left = vZero <;>
    by_cases hr : restrict U p.right = vZero <;>
    by_cases he : restrict U p.left = restrict U p.right <;> simp [hl, hr, he]

theorem total_length (U : LinVec) (ps : List TaggedProduct) :
    (ps.flatMap (generators U)).length = touching U ps + double U ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hb := generators_length U p
    unfold touching double at *
    cases hp : generators U p with
    | nil => simpa [hp] using ih
    | cons x xs =>
      cases xs with
      | nil => simp [hp, ih]; omega
      | cons y ys =>
        cases ys with
        | nil => simp [hp, ih]; omega
        | cons z zs => simp [hp] at hb

/-- Every touching product pays one incidence, and a product whose two
restricted operands are independent pays one additional incidence. -/
theorem touching_quota {n : Nat} (U : LinVec) (ps : List TaggedProduct)
    (u row : Fin n → Fin 32) (out : Fin n → Fin 16)
    (hu : ∀ i, U (u i) = true)
    (hinj : ∀ i j, row i = row j → i = j)
    (hcol : ∀ i, totalColumn ps (u i) (out i) = unitVec (row i)) :
    n ≤ touching U ps + double U ps := by
  rw [← total_length]
  exact singleton_quota U ps u row out hu hinj hcol

/-- The tags can be omitted when each output is separately known to lie in
the same span of exact physical wedges. -/
def untagged (ws : List (LinVec × LinVec)) : List TaggedProduct :=
  ws.map fun w => ⟨w.1, w.2, fun _ => true⟩

theorem contraction_of_span (U : LinVec) (ws : List (LinVec × LinVec))
    (u : Fin 32) (hu : U u = true) {q : QuadForm}
    (hq : InSpan quadXorMod (ws.map fun w => wedge w.1 w.2) q) :
    InSpan linXorMod ((untagged ws).flatMap (generators U)) (iota q u) := by
  obtain ⟨m, hm, rfl⟩ := hq
  clear hm
  induction ws generalizing m with
  | nil => exact inSpan_zero linXorMod []
  | cons w ws ih =>
    let p : TaggedProduct := ⟨w.1, w.2, fun _ => true⟩
    let tail := (untagged ws).flatMap (generators U)
    change InSpan linXorMod (generators U p ++ tail)
      (iota (comb quadXorMod (wedge w.1 w.2 :: ws.map (fun w => wedge w.1 w.2)) m) u)
    have ht := inSpan_mono linXorMod tail
      (fun v hv => inSpan_mem linXorMod (generators U p ++ tail) (by simp [hv]))
      (ih (m / 2))
    have hp := inSpan_mono linXorMod (generators U p)
      (fun v hv => inSpan_mem linXorMod (generators U p ++ tail) (by simp [hv]))
      (local_span U p u 0 hu)
    have he : column p u 0 = iota (wedge w.1 w.2) u := by
      funext j
      simp [column, vScale, p, iota]
    rw [he] at hp
    simp only [comb]
    split
    · exact inSpan_add linXorMod _ hp ht
    · exact ht

def leftInput (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
def rightInput (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

private theorem left_singleton_point :
    ∀ (i k j : Fin 4) (v : Fin 32),
      iota (cOut i j) (leftInput i k) v = unitVec (rightInput k j) v := by decide

private theorem right_singleton_point :
    ∀ (i k j : Fin 4) (v : Fin 32),
      iota (cOut i j) (rightInput k j) v = unitVec (leftInput i k) v := by decide

def Partner (U : LinVec) (r : Fin 32) : Prop :=
  ∃ i k j : Fin 4,
    (U (leftInput i k) = true ∧ r = rightInput k j) ∨
    (U (rightInput k j) = true ∧ r = leftInput i k)

instance (U : LinVec) (r : Fin 32) : Decidable (Partner U r) := by
  unfold Partner
  infer_instance

def partnerRows (U : LinVec) : List (Fin 32) :=
  (List.finRange 32).filter fun r => decide (Partner U r)

/-- Distinct partner rows exposed by unopened matrix entries consume
independent incidences in the exact physical product list. -/
theorem matmul_quota {n : Nat} (U : LinVec) (ws : List (LinVec × LinVec))
    (row : Fin n → Fin 32)
    (hinj : ∀ i j, row i = row j → i = j)
    (hpartner : ∀ r, Partner U (row r))
    (hspan : ∀ i j, InSpan quadXorMod (ws.map fun w => wedge w.1 w.2) (cOut i j)) :
    n ≤ touching U (untagged ws) + double U (untagged ws) := by
  rw [← total_length]
  apply unit_quota _ row hinj
  intro r
  obtain ⟨i,k,j,h | h⟩ := hpartner r
  · rw [h.2, ← funext (left_singleton_point i k j)]
    exact contraction_of_span U ws _ h.1 (hspan i j)
  · rw [h.2, ← funext (right_singleton_point i k j)]
    exact contraction_of_span U ws _ h.1 (hspan i j)

theorem partner_quota (U : LinVec) (ws : List (LinVec × LinVec))
    (hspan : ∀ i j, InSpan quadXorMod (ws.map fun w => wedge w.1 w.2) (cOut i j)) :
    (partnerRows U).length ≤ touching U (untagged ws) + double U (untagged ws) := by
  apply matmul_quota U ws (partnerRows U).get _ _ hspan
  · intro i j h
    have hn : (partnerRows U).Nodup := List.Pairwise.filter _ (List.nodup_finRange 32)
    apply Fin.ext
    exact (hn.getElem_inj).mp h
  · intro r
    have hm := List.get_mem (partnerRows U) r
    exact of_decide_eq_true (List.mem_filter.mp hm).2

open Matmul4x4.Spec in
/-- The all-output quota on the exact physical multiplication list of a valid
program. At an unopened-input cut, preceding operands restrict to zero. -/
theorem program_quota (p : Program) (hv : ValidMatmul4x4 p) (U : LinVec) :
    let ps := untagged (FourUse.collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs)
    (partnerRows U).length ≤ touching U ps + double U ps := by
  obtain ⟨_, _, _, m, c, hr, hc⟩ := TierDecomp.unpack_valid p hv
  exact partner_quota U _ (ExactProducts.spans_outputs p hr hc)

end Matmul4x4.Proofs.UnopenedFlattening
