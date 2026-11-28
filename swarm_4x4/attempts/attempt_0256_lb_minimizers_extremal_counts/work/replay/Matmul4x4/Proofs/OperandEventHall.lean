import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.OperandEventHall

open Matmul4x4.Spec Pigeonhole Algebra FourUse

private def bitRows : XorMod (Nat → Bool) where
  zero := fun _ => false
  add x y := fun j => bxor (x j) (y j)
  add_zero x := funext fun j => bxor_false (x j)
  zero_add x := funext fun j => false_bxor (x j)
  add_comm x y := funext fun j => bxor_comm (x j) (y j)
  add_assoc x y z := funext fun j => bxor_assoc (x j) (y j) (z j)
  add_self x := funext fun j => bxor_self (x j)

private def project {V : Type} (eval : Nat → V → Bool) (coords : List Nat) (g : V) :
    Nat → Bool :=
  fun j => if j < coords.length then eval (nthDef 0 coords j) g else false

def incident {V : Type} (eval : Nat → V → Bool) (coords : List Nat) (g : V) : Bool :=
  coords.any (fun j => eval j g)

private theorem projected_span {V : Type} (M : XorMod V) (eval : Nat → V → Bool)
    (hz : ∀ j, eval j M.zero = false)
    (ha : ∀ j x y, eval j (M.add x y) = bxor (eval j x) (eval j y))
    (coords : List Nat) (gs : List V) (v : V) (hv : InSpan M gs v) :
    InSpan bitRows (((gs.filter (incident eval coords)).map (project eval coords)))
      (project eval coords v) := by
  obtain ⟨mask, hmask, rfl⟩ := hv
  clear hmask
  induction gs generalizing mask with
  | nil =>
    have e : project eval coords M.zero = bitRows.zero := by
      funext j
      by_cases hj : j < coords.length <;> simp [project, hz, bitRows, hj]
    simpa [comb, e] using inSpan_zero bitRows []
  | cons g gs ih =>
    let proj := project eval coords
    let tail := (gs.filter (incident eval coords)).map proj
    let all := ((g :: gs).filter (incident eval coords)).map proj
    have sub : ∀ x ∈ tail, InSpan bitRows all x := by
      intro x hx
      apply inSpan_mem
      have incl : tail ⊆ all := by
        intro y hy
        by_cases h : incident eval coords g = true
        · simpa [all, tail, h] using (List.mem_cons_of_mem (proj g) hy)
        · simpa [all, tail, Bool.eq_false_iff.mpr h] using hy
      exact incl hx
    have rest := inSpan_mono bitRows tail sub (ih (mask / 2))
    change InSpan bitRows all (proj (comb M (g :: gs) mask))
    unfold comb
    split
    · have head : InSpan bitRows all (proj g) := by
        by_cases h : incident eval coords g = true
        · apply inSpan_mem
          simp [all, h]
        · have zero : proj g = bitRows.zero := by
            funext j
            by_cases hj : j < coords.length
            · have hm := nthDef_mem 0 coords j hj
              have he : eval (nthDef 0 coords j) g = false := by
                apply Bool.eq_false_iff.mpr
                intro ht
                exact h (List.any_eq_true.mpr ⟨_, hm, ht⟩)
              simp [proj, project, hj, he, bitRows]
            · simp [proj, project, hj, bitRows]
          rw [zero]
          exact inSpan_zero bitRows all
      have hadd (x y : V) : proj (M.add x y) = bitRows.add (proj x) (proj y) := by
        funext j
        by_cases hj : j < coords.length <;> simp [proj, project, bitRows, hj, ha, bxor]
      rw [hadd]
      exact inSpan_add bitRows all head rest
    · exact rest

def slice (u : Fin 32) (t : Nat) (g : QuadForm) : Bool :=
  eval4 u t (iota g u)

private def outputAt (u : Fin 32) (t : Fin 4) : QuadForm :=
  if _ : u.val < 16 then cOut ⟨u.val / 4, by omega⟩ t
  else cOut t ⟨(u.val - 16) % 4, by omega⟩

private theorem slice_output (u : Fin 32) (s t : Nat) (hs : s < 4) (ht : t < 4) :
    slice u t (outputAt u ⟨s, hs⟩) = (s == t) := by
  have h := eval4_vs4_pivots u hs ht
  by_cases hu : u.val < 16
  · simpa [slice, outputAt, vs4, hu, nthDef_finList_map _ _ ⟨s, hs⟩] using h
  · simpa [slice, outputAt, vs4, hu, nthDef_finList_map _ _ ⟨s, hs⟩] using h

private theorem coordinate_hall (gs : List QuadForm) (ev : Nat → QuadForm → Bool)
    (hz : ∀ j, ev j quadXorMod.zero = false)
    (ha : ∀ j x y, ev j (quadXorMod.add x y) = bxor (ev j x) (ev j y))
    (coords : List Nat) (nd : NoDup coords)
    (target : ∀ s ∈ coords, QuadForm)
    (output_span : ∀ s hs, InSpan quadXorMod gs (target s hs))
    (output_pivot : ∀ s hs t (_ : t ∈ coords), ev t (target s hs) = (s == t)) :
    coords.length ≤ (gs.filter (incident ev coords)).length := by
  let rows := (gs.filter (incident ev coords)).map (project ev coords)
  let unit (s : Nat) : Nat → Bool := fun j => j < coords.length && (s == nthDef 0 coords j)
  let units := coords.map unit
  have hlen : units.length = coords.length := List.length_map _
  have hmem : ∀ v ∈ units, InSpan bitRows rows v := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    have hp := projected_span quadXorMod ev hz ha coords gs
      (target s hs) (output_span s hs)
    have eq : project ev coords (target s hs) = unit s := by
      funext j
      by_cases hj : j < coords.length
      · simpa [project, unit, hj] using output_pivot s hs (nthDef 0 coords j) (nthDef_mem 0 coords j hj)
      · simp [project, unit, hj]
    exact eq ▸ hp
  have pivot (i j : Nat) (hi : i < units.length) (hj : j < units.length) :
      nthDef bitRows.zero units i j = (i == j) := by
    rw [hlen] at hi hj
    have hmap : ∀ (xs : List Nat) (k : Nat), k < xs.length →
        nthDef bitRows.zero (xs.map unit) k = unit (nthDef 0 xs k) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => rfl
        | succ k => exact ih k (by simpa using hk)
    change nthDef bitRows.zero (coords.map unit) i j = _
    rw [hmap _ _ hi]
    simp only [unit, hj, decide_true, Bool.true_and]
    by_cases e : i = j
    · simp [e]
    · have he : nthDef 0 coords i ≠ nthDef 0 coords j :=
        fun h => e (nthDef_inj_of_noDup 0 coords nd i j hi hj h)
      rw [beq_false_of_ne' he, beq_false_of_ne' e]
  have h := pivots_le_length bitRows rows units (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) pivot hmem
  simpa [hlen, rows] using h

noncomputable def exactWedges (p : Program) : List QuadForm :=
  (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).map
    (fun w => wedge w.1 w.2)

/-- Every subset of the four slice coordinates has at least as many incident
exact-product occurrences as coordinates. List multiplicity keeps distinct
physical multiplication events separate even if their wedges agree. -/
theorem slice_hall (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (u : Fin 32) (coords : List Nat) (nd : NoDup coords)
    (bounds : ∀ j ∈ coords, j < 4) :
    let gs := exactWedges p
    coords.length ≤ (gs.filter (incident (slice u) coords)).length := by
  intro gs
  apply coordinate_hall gs (slice u) (fun j => eval4_zero u j)
    (fun j x y => eval4_add u j (iota x u) (iota y u)) coords nd
    (fun s hs => outputAt u ⟨s, bounds s hs⟩)
  · intro s hs
    unfold outputAt
    split <;> exact ExactProducts.spans_outputs p hr hc _ _
  · intro s hs t ht
    exact slice_output u s t (bounds s hs) (bounds t ht)

/-- Coefficient of the k-th summand of the indicated output. -/
def block (k : Fin 4) (t : Nat) (g : QuadForm) : Bool :=
  if ht : t < 16 then
    g ⟨4 * (t / 4) + k.val, by omega⟩ ⟨16 + 4 * k.val + t % 4, by omega⟩
  else false

private theorem block_pivot_table :
    (finList 4).all (fun k =>
      (finList 16).all (fun s =>
        (finList 16).all (fun t =>
          block k t.val (cOutIdx s) == (s.val == t.val)))) = true := by decide

/-- A fixed contraction index gives sixteen independent output coordinates.
Every subset must match to distinct physical products within this block. -/
theorem block_hall (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (k : Fin 4) (coords : List Nat) (nd : NoDup coords)
    (bounds : ∀ j ∈ coords, j < 16) :
    let gs := exactWedges p
    coords.length ≤ (gs.filter (incident (block k) coords)).length := by
  intro gs
  have hz (j : Nat) : block k j quadXorMod.zero = false := by
    unfold block
    split <;> rfl
  have ha (j : Nat) (x y : QuadForm) :
      block k j (quadXorMod.add x y) = bxor (block k j x) (block k j y) := by
    unfold block
    split <;> rfl
  apply coordinate_hall gs (block k) hz ha coords nd
    (fun s hs => cOutIdx ⟨s, bounds s hs⟩)
  · intro s hs
    exact ExactProducts.spans_outputs p hr hc _ _
  · intro s hs t ht
    exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
      (forall_fin_of_all _ block_pivot_table k) ⟨s, bounds s hs⟩) ⟨t, bounds t ht⟩)

/-- Each physical multiplication occurrence uses its own slot, and the slot
includes its realized wedge among its options. Extra slots are allowed. -/
inductive Supplies : List QuadForm → List (List QuadForm) → Prop
  | nil : Supplies [] []
  | extra {gs events} (options : List QuadForm) :
      Supplies gs events → Supplies gs (options :: events)
  | event {g gs options events} :
      g ∈ options → Supplies gs events → Supplies (g :: gs) (options :: events)

def eventIncident (ev : Nat → QuadForm → Bool) (coords : List Nat)
    (options : List QuadForm) : Bool :=
  options.any (incident ev coords)

theorem Supplies.neighbors_le {gs events} (supplies : Supplies gs events)
    (ev : Nat → QuadForm → Bool) (coords : List Nat) :
    (gs.filter (incident ev coords)).length ≤
      (events.filter (eventIncident ev coords)).length := by
  induction supplies with
  | nil => simp
  | extra options _ ih =>
    by_cases h : eventIncident ev coords options = true
    · simp [h]; omega
    · simpa [Bool.eq_false_iff.mpr h] using ih
  | @event g gs options events member _ ih =>
    by_cases h : incident ev coords g = true
    · have he : eventIncident ev coords options = true :=
        List.any_eq_true.mpr ⟨g, member, h⟩
      simpa [h, he] using ih
    · by_cases he : eventIncident ev coords options = true
      · simp [Bool.eq_false_iff.mpr h, he]; omega
      · simpa [Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr he] using ih

/-- Every relaxation that can supply the actual trace's occurrences satisfies
the slice and contraction-block Hall inequalities. -/
theorem relaxed_hall (p : Program) (hv : ValidMatmul4x4 p)
    (events : List (List QuadForm)) (supplies : Supplies (exactWedges p) events) :
    (∀ (u : Fin 32) (coords : List Nat), NoDup coords → (∀ j ∈ coords, j < 4) →
      coords.length ≤ (events.filter (eventIncident (slice u) coords)).length) ∧
    (∀ (k : Fin 4) (coords : List Nat), NoDup coords → (∀ j ∈ coords, j < 16) →
      coords.length ≤ (events.filter (eventIncident (block k) coords)).length) := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
  constructor
  · intro u coords nd bounds
    exact Nat.le_trans (slice_hall p hr hc u coords nd bounds) (supplies.neighbors_le _ _)
  · intro k coords nd bounds
    exact Nat.le_trans (block_hall p hr hc k coords nd bounds) (supplies.neighbors_le _ _)

end Matmul4x4.Proofs.OperandEventHall
