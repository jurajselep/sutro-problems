import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.IsotropicRestriction

open Matmul4x4.Spec Pigeonhole Algebra SpaceTime FourUse

/-- Evaluate a linear form on the XOR of the indicated input unit vectors. -/
def evaluate (v : LinVec) : List (Fin 32) → Bool
  | [] => false
  | i :: rest => bxor (v i) (evaluate v rest)

private theorem evaluate_zero (xs : List (Fin 32)) :
    evaluate vZero xs = false := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [evaluate, vZero, ih, bxor_false]

private theorem evaluate_add (u v : LinVec) (xs : List (Fin 32)) :
    evaluate (vAdd u v) xs = bxor (evaluate u xs) (evaluate v xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [evaluate, vAdd, ih]
    cases u i <;> cases v i <;> cases evaluate u xs <;> cases evaluate v xs <;> rfl

private theorem evaluate_wedge (u v : LinVec) (j : Fin 32) (xs : List (Fin 32)) :
    evaluate (fun i => wedge u v i j) xs =
      bxor (evaluate u xs && v j) (u j && evaluate v xs) := by
  induction xs with
  | nil => cases v j <;> cases u j <;> rfl
  | cons i xs ih =>
    simp only [evaluate, ih]
    unfold wedge
    cases u i <;> cases v i <;> cases u j <;> cases v j <;>
      cases evaluate u xs <;> cases evaluate v xs <;> rfl

private theorem evaluate_scales (a b : Bool) (u v : LinVec) (xs : List (Fin 32)) :
    evaluate (fun i => bxor (a && v i) (u i && b)) xs =
      bxor (a && evaluate v xs) (evaluate u xs && b) := by
  induction xs with
  | nil => cases a <;> cases b <;> rfl
  | cons i xs ih =>
    simp only [evaluate, ih]
    cases a <;> cases b <;> cases u i <;> cases v i <;>
      cases evaluate u xs <;> cases evaluate v xs <;> rfl

/-- Pull back a form along a linear map given by its 32 columns.
Unused columns may be empty. -/
def pull (cols : Fin 32 → List (Fin 32)) (q : QuadForm) : QuadForm :=
  fun i j => evaluate (fun b => evaluate (fun a => q a b) (cols i)) (cols j)

def pullLinear (cols : Fin 32 → List (Fin 32)) (v : LinVec) : LinVec :=
  fun i => evaluate v (cols i)

theorem pull_wedge (cols : Fin 32 → List (Fin 32)) (u v : LinVec) :
    pull cols (wedge u v) = wedge (pullLinear cols u) (pullLinear cols v) := by
  funext i j
  unfold pull
  have h : (fun b => evaluate (fun a => wedge u v a b) (cols i)) =
      (fun b => bxor (evaluate u (cols i) && v b) (u b && evaluate v (cols i))) :=
    funext fun b => evaluate_wedge u v b (cols i)
  rw [h, evaluate_scales]
  rfl

private theorem pull_zero (cols : Fin 32 → List (Fin 32)) :
    pull cols qZero = qZero := by
  funext i j
  simp [pull, qZero, ← show vZero = (fun _ => false) from rfl, evaluate_zero]

private theorem pull_add (cols : Fin 32 → List (Fin 32)) (x y : QuadForm) :
    pull cols (qAdd x y) = qAdd (pull cols x) (pull cols y) := by
  funext i j
  change evaluate (fun b => evaluate (vAdd (fun a => x a b) (fun a => y a b)) (cols i))
    (cols j) = _
  simp only [evaluate_add]
  exact evaluate_add _ _ _

/-- A selected pair plane becomes isotropic if its image has dimension at most one. -/
theorem pull_wedge_zero (cols : Fin 32 → List (Fin 32)) (u v : LinVec)
    (h : pullLinear cols u = vZero ∨ pullLinear cols v = vZero ∨
      pullLinear cols u = pullLinear cols v) :
    pull cols (wedge u v) = qZero := by
  rw [pull_wedge]
  rcases h with h | h | h
  · rw [h]; funext i j; simp [wedge, vZero, qZero, bxor_false]
  · rw [h]; funext i j; simp [wedge, vZero, qZero, bxor_false]
  · rw [h, wedge_self]

private theorem rank_comb (cols : Fin 32 → List (Fin 32))
    (forms : List QuadForm) (limits : QuadForm → Nat)
    (hl : ∀ q ∈ forms, ImDimLe (pull cols q) (limits q)) (mask : Nat) :
    ImDimLe (pull cols (comb quadXorMod forms mask))
      (sumList limits forms) := by
  induction forms generalizing mask with
  | nil =>
    change ImDimLe (pull cols qZero) 0
    rw [pull_zero]
    exact imDimLe_zero
  | cons q rest ih =>
    have htail := ih (fun x hx => hl x (List.Mem.tail _ hx)) (mask / 2)
    simp only [comb, sumList]
    split
    · change ImDimLe (pull cols (qAdd q (comb quadXorMod rest (mask / 2)))) _
      rw [pull_add]
      exact imDimLe_add (hl q (List.Mem.head _)) htail
    · exact imDimLe_mono (Nat.le_add_left _ _) htail

/-- The pullback of one target has rank at most twice the number of
unrestricted product occurrences. The retained pool can contain all options. -/
theorem budget (cols : Fin 32 → List (Fin 32))
    (kept other : List (LinVec × LinVec)) (target : QuadForm)
    (hkill : ∀ w ∈ kept, pull cols (wedge w.1 w.2) = qZero)
    (hspan : InSpan quadXorMod ((kept ++ other).map (fun w => wedge w.1 w.2)) target) :
    ImDimLe (pull cols target) (2 * other.length) := by
  obtain ⟨mask, _, he⟩ := hspan
  classical
  let keptForms := kept.map (fun w => wedge w.1 w.2)
  let limits := fun q => if q ∈ keptForms then 0 else 2
  have hcount : ∀ xs : List (LinVec × LinVec),
      sumList limits ((kept ++ xs).map (fun w => wedge w.1 w.2)) ≤ 2 * xs.length := by
    intro xs
    have hk : ∀ ys : List QuadForm, ys ⊆ keptForms → ∀ zs : List QuadForm,
        sumList limits (ys ++ zs) = sumList limits zs := by
      intro ys
      induction ys with
      | nil => intros; rfl
      | cons y ys ih =>
        intro hsub zs
        simp only [List.cons_append, sumList, limits, ite_eq_left (hsub (List.Mem.head _)),
          Nat.zero_add]
        exact ih (fun _ hy => hsub (List.Mem.tail _ hy)) zs
    rw [List.map_append, hk keptForms (fun _ h => h)]
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.map_cons, sumList, List.length_cons]
      have hlimit : limits (wedge x.1 x.2) ≤ 2 := by
        unfold limits
        split <;> omega
      omega
  rw [← he]
  apply imDimLe_mono (hcount other)
  apply rank_comb
  intro q hq
  by_cases hk : q ∈ keptForms
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
    simp only [limits, ite_eq_left hk, hkill w hw]
    exact imDimLe_zero
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
    simp only [limits, ite_eq_right hk, pull_wedge]
    exact imDimLe_wedge _ _

theorem program_budget (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (cols : Fin 32 → List (Fin 32)) (kept other : List (LinVec × LinVec))
    (hcover : ∀ w ∈ collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, w ∈ kept ++ other)
    (hkill : ∀ w ∈ kept, pull cols (wedge w.1 w.2) = qZero)
    (target : QuadForm) (htarget : InSpan quadXorMod cOutList target) :
    ImDimLe (pull cols target) (2 * other.length) := by
  apply budget cols kept other target hkill
  refine inSpan_mono quadXorMod cOutList ?_ htarget
  intro q hq
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hq
  refine inSpan_mono quadXorMod _ ?_ (ExactProducts.spans_outputs p hr hc _ _)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact inSpan_mem _ _ (List.mem_map.mpr ⟨w, hcover w hw, rfl⟩)

end Matmul4x4.Proofs.IsotropicRestriction
