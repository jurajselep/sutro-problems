import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.OutputTagDeadline

open Pigeonhole Algebra

/-- One product occurrence, with its two input vectors and its backward output tag. -/
structure ProductTag (V : Type) where
  lhs : LinVec
  rhs : LinVec
  tag : V

/-- The vector of output coefficients of the unordered pair of input coordinates. -/
def coefficient {V : Type} (M : XorMod V) (u v : Fin 32) : List (ProductTag V) → V
  | [] => M.zero
  | product :: rest =>
    if wedge product.lhs product.rhs u v then
      M.add product.tag (coefficient M u v rest)
    else coefficient M u v rest

theorem coefficient_inSpan {V : Type} (M : XorMod V) (u v : Fin 32)
    (products : List (ProductTag V)) :
    InSpan M (products.map ProductTag.tag) (coefficient M u v products) := by
  induction products with
  | nil => exact inSpan_zero M []
  | cons product rest ih =>
    have tail : InSpan M ((product :: rest).map ProductTag.tag)
        (coefficient M u v rest) :=
      inSpan_mono M (rest.map ProductTag.tag)
        (fun _ h => inSpan_mem M _ (List.mem_cons_of_mem _ h)) ih
    by_cases active : wedge product.lhs product.rhs u v = true
    · simpa only [coefficient, ite_eq_left active] using
        inSpan_add M ((product :: rest).map ProductTag.tag)
          (inSpan_mem M _ (List.mem_cons_self ..)) tail
    · simpa only [coefficient, ite_eq_right active] using tail

theorem coefficient_append {V : Type} (M : XorMod V) (u v : Fin 32)
    (pre post : List (ProductTag V)) :
    coefficient M u v (pre ++ post) =
      M.add (coefficient M u v pre) (coefficient M u v post) := by
  induction pre with
  | nil => exact (M.zero_add _).symm
  | cons product rest ih =>
    by_cases active : wedge product.lhs product.rhs u v = true
    · simp only [List.cons_append, coefficient, ite_eq_left active, ih, M.add_assoc]
    · simp only [List.cons_append, coefficient, ite_eq_right active, ih]

/-- Before the first read of `u`, all prefix operands have zero coefficient at
`u`. Every demanded output coefficient of a pair involving `u` must therefore
lie in the span of the tags of the remaining product occurrences. -/
theorem unopened_output_span {V : Type} (M : XorMod V) (u v : Fin 32)
    (pre post : List (ProductTag V))
    (unopened : ∀ product ∈ pre, product.lhs u = false ∧ product.rhs u = false) :
    InSpan M (post.map ProductTag.tag) (coefficient M u v (pre ++ post)) := by
  have prefixZero : coefficient M u v pre = M.zero := by
    induction pre with
    | nil => rfl
    | cons product rest ih =>
      obtain ⟨leftZero, rightZero⟩ := unopened product (List.mem_cons_self ..)
      simp only [coefficient, wedge, leftZero, rightZero, Bool.false_and,
        Bool.and_false, bxor_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun row h => unopened row (List.mem_cons_of_mem _ h))
  rw [coefficient_append, prefixZero, M.zero_add]
  exact coefficient_inSpan M u v post


abbrev OutputVec := Fin 16 → Bool

def outputXor : XorMod OutputVec where
  zero := fun _ => false
  add x y := fun i => bxor (x i) (y i)
  add_zero x := by funext i; exact bxor_false (x i)
  zero_add x := by funext i; exact false_bxor (x i)
  add_comm x y := by funext i; exact bxor_comm (x i) (y i)
  add_assoc x y z := by funext i; exact bxor_assoc (x i) (y i) (z i)
  add_self x := by funext i; exact bxor_self (x i)

private def attachTags (masks : Fin 16 → Nat) :
    List (LinVec × LinVec) → List (ProductTag OutputVec)
  | [] => []
  | (a, b) :: rest =>
    ⟨a, b, fun o => masks o % 2 == 1⟩ :: attachTags (fun o => masks o / 2) rest

def operands {V : Type} (products : List (ProductTag V)) : List (LinVec × LinVec) :=
  products.map (fun p => (p.lhs, p.rhs))

private theorem attachTags_operands (ws : List (LinVec × LinVec)) (masks : Fin 16 → Nat) :
    operands (attachTags masks ws) = ws := by
  induction ws generalizing masks with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    change (a, b) :: operands (attachTags (fun o => masks o / 2) rest) = _
    rw [ih]

private theorem attachTags_coefficient (ws : List (LinVec × LinVec)) (masks : Fin 16 → Nat)
    (u v : Fin 32) (o : Fin 16) :
    coefficient outputXor u v (attachTags masks ws) o =
      comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) (masks o) u v := by
  induction ws generalizing masks with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    simp only [attachTags, coefficient, List.map_cons, comb]
    have htail := ih (fun o => masks o / 2)
    by_cases hw : wedge a b u v = true <;>
      by_cases hb : (masks o % 2 == 1) = true <;>
      simp only [ite_eq_left, hb, hw]
    · change bxor (masks o % 2 == 1) _ = bxor (wedge a b u v) _
      rw [hb, hw, htail]
    · change bxor (masks o % 2 == 1) _ = _
      have bitZero := Bool.eq_false_iff.mpr hb
      rw [bitZero, false_bxor]
      exact htail
    · change _ = bxor (wedge a b u v) _
      have wedgeZero := Bool.eq_false_iff.mpr hw
      rw [wedgeZero, false_bxor]
      exact htail
    · exact htail

open Matmul4x4.Spec

/-- One common list of sixteen-coordinate tags on the chronological exact product
occurrences represents all pair coefficients simultaneously. -/
theorem output_tags_exist (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m, c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    ∃ tags : List (ProductTag OutputVec),
      operands tags =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ u v o, coefficient outputXor u v tags o = cOutIdx o u v := by
  classical
  let ws := FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  have expansions (o : Fin 16) :
      InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOutIdx o) :=
    ExactProducts.spans_outputs p hr hc _ _
  let masks (o : Fin 16) := Classical.choose (expansions o)
  refine ⟨attachTags masks ws, attachTags_operands ws masks, ?_⟩
  intro u v o
  rw [attachTags_coefficient]
  exact congrFun (congrFun (Classical.choose_spec (expansions o)).2 u) v


open TierDecomp SpaceTime FourUse

private theorem no_address_hits (m : Mem) (home : Nat) (srcs : List Nat)
    (quiet : home ∉ srcs) : addrQZHits home m srcs = 0 := by
  induction srcs with
  | nil => rfl
  | cons src rest ih =>
    have neq : src ≠ home := fun h => quiet (h ▸ List.mem_cons_self ..)
    have tail := ih (fun h => quiet (List.mem_cons_of_mem _ h))
    rw [addrQZHits] at tail ⊢
    simp only [sumList, tail, Nat.add_zero]
    cases h : memGet m src <;> simp [neq, b2n]

/-- The two pieces of the exact collector retain the original output liveness,
as in CutMatching.exact_split. An unread original has no support in any prefix
operand, including if its home has already been overwritten. -/
private theorem unopened_split (pre post : List Inst) (outs : List Nat)
    {m n : Mem} {c cn : Nat} (run : runOps m c pre = some (n, cn))
    (degrees : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ front, collectEssMulWedgesExact m (pre ++ post) outs =
      front ++ collectEssMulWedgesExact n post outs ∧
      ∀ (u : Fin 32) (home : Nat), invU u home m →
        (∀ i ∈ pre, home ∉ instSrcs i) →
        ∀ w ∈ front, w.1 u = false ∧ w.2 u = false := by
  classical
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨[], rfl, by simp⟩
  | cons i pre ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some pair =>
      obtain ⟨next, k⟩ := pair
      rw [hs] at run
      obtain ⟨front, eq, zero⟩ := ih run (stepInst_preserves_validDeg degrees hs)
      have skip (u : Fin 32) (home : Nat) (inv : invU u home m)
          (quiet : ∀ j ∈ i :: pre, home ∉ instSrcs j) :
          ∀ w ∈ front, w.1 u = false ∧ w.2 u = false := by
        have noHit := no_address_hits m home (instSrcs i) (quiet i (List.mem_cons_self ..))
        have nextInv := invU_step_preserved hs degrees inv (by rw [noHit]; split <;> rfl)
        exact zero u home nextInv (fun j hj => quiet j (List.mem_cons_of_mem _ hj))
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      cases i with
      | add | sub | copy =>
        exact ⟨front, by simpa only [List.cons_append, collectEssMulWedgesExact, hs0] using eq, skip⟩
      | mul d a b =>
        obtain ⟨x, y, z, hx, hy, _, rfl⟩ := stepInst_mul_inv hs
        simp only [List.cons_append, collectEssMulWedgesExact, hs0, hx, hy, memGet_memSet_eq]
        split
        · refine ⟨(lOfPoly x, lOfPoly y) :: front, by rw [eq]; rfl, ?_⟩
          intro u home inv quiet w hw
          have noRead := quiet _ (List.mem_cons_self ..)
          rcases List.mem_cons.mp hw with rfl | hw
          · constructor
            · apply Bool.eq_false_iff.mpr
              intro active
              exact noRead ((inv a x hx active).1 ▸ (by simp [instSrcs] : a ∈ instSrcs (.mul d a b)))
            · apply Bool.eq_false_iff.mpr
              intro active
              exact noRead ((inv b y hy active).1 ▸ (by simp [instSrcs] : b ∈ instSrcs (.mul d a b)))
          · exact skip u home inv quiet w hw
        · exact ⟨front, eq, skip⟩

/-- A single chronological tag assignment witnesses the deadline constraint
at every physical cut, for each input whose home has yet to be read. -/
theorem program_output_deadlines (p : Program) (valid : ValidMatmul4x4 p) :
    ∃ tags : List (ProductTag OutputVec),
      operands tags = collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (pre post : List Inst) (m : Mem) (c : Nat),
        p.ops = pre ++ post →
        runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m, c) →
        ∃ front back, tags = front ++ back ∧
          operands back = collectEssMulWedgesExact m post p.outputs ∧
          ∀ u : Fin 32, (∀ i ∈ pre, nthDef 0 p.inputs u.val ∉ instSrcs i) →
            ∀ v : Fin 32,
              InSpan outputXor (back.map ProductTag.tag) (fun o => cOutIdx o u v) := by
  obtain ⟨len, _, _, _, _, run, outputs⟩ := unpack_valid p valid
  obtain ⟨tags, order, coeff⟩ := output_tags_exist p run outputs
  refine ⟨tags, order, ?_⟩
  intro pre post m c split prefixRun
  have deg a v h := (initMem_validDeg_and_qZero p.inputs a v h).1
  obtain ⟨ws, eq, zero⟩ := unopened_split pre post p.outputs prefixRun deg
  have tagOrder : operands tags = ws ++ collectEssMulWedgesExact m post p.outputs := by
    rw [order, split, eq]
  obtain ⟨front, back, tagSplit, frontOrder, backOrder⟩ := List.map_eq_append_iff.mp tagOrder
  refine ⟨front, back, tagSplit, backOrder, ?_⟩
  intro u quiet v
  have vanished (r : ProductTag OutputVec) (hr : r ∈ front) :
      r.lhs u = false ∧ r.rhs u = false := by
    apply zero u _ (invU_initMem p.inputs len u) quiet (r.lhs, r.rhs)
    rw [← frontOrder]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have demand : coefficient outputXor u v (front ++ back) = (fun o => cOutIdx o u v) := by
    funext o
    rw [← tagSplit]
    exact coeff u v o
  rw [← demand]
  exact unopened_output_span outputXor u v front back vanished


def leftCoord (i k : Fin 4) : Fin 32 := ⟨4 * i.val + k.val, by omega⟩

def rightCoord (k j : Fin 4) : Fin 32 := ⟨16 + 4 * k.val + j.val, by omega⟩

def outputUnit (i j : Fin 4) : OutputVec := fun o => o.val == 4 * i.val + j.val

/-- Pairing one entry of each input matrix along the shared index picks out
exactly the output at their row and column. This holds in either order. -/
theorem pair_coefficients : ∀ i k j : Fin 4, ∀ o : Fin 16,
    cOutIdx o (leftCoord i k) (rightCoord k j) = outputUnit i j o ∧
    cOutIdx o (rightCoord k j) (leftCoord i k) = outputUnit i j o := by decide

theorem output_unit_in_suffix (back : List (ProductTag OutputVec)) (i k j : Fin 4)
    (unopened : ∃ u : Fin 32,
      (u = leftCoord i k ∨ u = rightCoord k j) ∧
      ∀ v : Fin 32, InSpan outputXor (back.map ProductTag.tag) (fun o => cOutIdx o u v)) :
    InSpan outputXor (back.map ProductTag.tag) (outputUnit i j) := by
  obtain ⟨u, hu, hspan⟩ := unopened
  rcases hu with rfl | rfl
  · rw [← funext (fun o => (pair_coefficients i k j o).1)]
    exact hspan (rightCoord k j)
  · rw [← funext (fun o => (pair_coefficients i k j o).2)]
    exact hspan (leftCoord i k)

end Matmul4x4.Proofs.OutputTagDeadline
