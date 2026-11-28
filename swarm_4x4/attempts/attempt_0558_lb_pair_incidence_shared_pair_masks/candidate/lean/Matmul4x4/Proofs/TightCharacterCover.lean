import Matmul4x4.Proofs.LeafCharacterInverses
import Matmul4x4.Proofs.InverseLeaf

namespace Matmul4x4.Proofs.TightCharacterCover
open Pigeonhole Algebra CharacterIntersection

/-- The second character, viewed as an operator using the first character
to identify vectors and covectors. -/
def characterOperator (first second : Fin 16) (x : LinVec) : LinVec :=
  applyForm (invForm first) (applyForm (form second) x)

/-- A subspace equal to its orthogonal complement for the first character
and isotropic for the second is stable under the character operator. -/
theorem characterOperator_mem (first second : Fin 16) (positive : 0 < first.val)
    (W : LinVec → Prop)
    (orthogonal : ∀ x, (∀ y, W y →
      InverseLeaf.pairing y (applyForm (form first) x) = false) → W x)
    (isotropic : ∀ x y, W x → W y →
      InverseLeaf.pairing y (applyForm (form second) x) = false)
    (x : LinVec) (hx : W x) : W (characterOperator first second x) := by
  apply orthogonal
  intro y hy
  unfold characterOperator
  rw [apply_inverse first positive]
  exact isotropic x y hx hy

/-- At most three binary labels cannot distinguish all sixteen scalars. -/
private theorem scalar_collision (label : Fin 16 → Fin 8) :
    ∃ a b, a ≠ b ∧ label a = label b := by
  classical
  apply Classical.byContradiction
  intro h
  let code := fun n : Nat => (label ⟨n % 16, Nat.mod_lt _ (by decide)⟩).val
  have hle := inj_le 8 16 code
    (fun n _ => (label ⟨n % 16, Nat.mod_lt _ (by decide)⟩).isLt) (by
      intro i j hi hj hij
      have hval : label ⟨i, hi⟩ = label ⟨j, hj⟩ :=
        Fin.ext (by simpa [code, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij)
      apply Classical.byContradiction
      intro hne
      exact h ⟨⟨i, hi⟩, ⟨j, hj⟩, fun he => hne (congrArg Fin.val he), hval⟩)
  omega

/-- Two restrictions in the same coordinate space agree in the forward direction
if their field-scalar translates can be compared using just three bits. The
recovery hypothesis expresses cancellation of a nonzero difference of scalars. -/
theorem mem_of_scalar_labels {V : Type} (scale : Fin 16 → V → V)
    (add : V → V → V) (left right : V → Prop) (label : V → Fin 8)
    (stable : ∀ a x, left x → left (scale a x))
    (cancel : ∀ a b x, a ≠ b → right (add (scale a x) (scale b x)) → right x)
    (coincide : ∀ x y, left x → left y → label x = label y → right (add x y))
    (x : V) (hx : left x) : right x := by
  obtain ⟨a, b, hab, same⟩ := scalar_collision (fun a => label (scale a x))
  exact cancel a b x hab (coincide _ _ (stable a x hx) (stable b x hx) same)

private def controlEdges : List (Nat × Nat × Nat) :=
  [(0, 1, 1), (1, 2, 6), (2, 3, 1), (3, 0, 7), (4, 5, 2), (5, 6, 12), (6, 7, 2), (7, 4, 14), (8, 9, 3), (9, 10, 10), (10, 11, 3), (11, 8, 9), (12, 13, 4), (13, 14, 11), (14, 15, 4), (15, 12, 15), (16, 17, 5), (17, 18, 13), (18, 19, 5), (19, 16, 8), (20, 21, 1), (21, 22, 6), (22, 23, 1), (23, 20, 7), (24, 25, 2), (25, 26, 12), (26, 27, 2), (27, 24, 14), (28, 29, 3), (29, 30, 10), (30, 31, 3), (31, 28, 9), (32, 33, 4), (33, 34, 11), (34, 35, 4), (35, 32, 15), (36, 37, 5), (37, 38, 13), (38, 39, 5), (39, 36, 8)]

private def firstCover : List Nat :=
  [0, 2, 9, 11, 12, 14, 16, 18, 21, 23, 28, 30, 33, 35, 36, 38]

private def secondCover : List Nat :=
  [0, 2, 9, 11, 12, 14, 16, 18, 21, 23, 28, 30, 33, 35, 37, 39]

private def selected (selector tag : Nat) : Bool :=
  bxor (bxor ((selector &&& tag).testBit 0) ((selector &&& tag).testBit 1))
       (bxor ((selector &&& tag).testBit 2) ((selector &&& tag).testBit 3))

theorem selected_eq_character :
    ∀ f t : Fin 16, selected f.val t.val = CharacterRows.charBit f t := by
  decide

private def isCover (cover : List Nat) (selector : Nat) : Bool :=
  controlEdges.all fun (u, v, tag) =>
    !selected selector tag || cover.contains u || cover.contains v

private def row (selector vertex : Nat) : Nat :=
  controlEdges.foldl (fun acc (u, v, tag) =>
    if selected selector tag then
      if vertex == u then acc ^^^ (1 <<< v)
      else if vertex == v then acc ^^^ (1 <<< u)
      else acc
    else acc) 0

private def activeRowsOutside (selector : Nat) (cover : List Nat) : Nat :=
  ((List.range 40).filter fun v => !cover.contains v && row selector v != 0).length

/-- Two adjacent tight covers from the leaf-free cycle control leave only
fourteen nonzero rows outside their union. -/
theorem cycle_control_certificate :
    firstCover.Nodup ∧ secondCover.Nodup ∧
    firstCover.length = 16 ∧ secondCover.length = 16 ∧
    (firstCover.filter fun v => !secondCover.contains v).length = 2 ∧
    (secondCover.filter fun v => !firstCover.contains v).length = 2 ∧
    isCover firstCover 1 = true ∧ isCover firstCover 12 = true ∧
    isCover secondCover 1 = true ∧ isCover secondCover 12 = true ∧
    activeRowsOutside 1 (firstCover ++ secondCover) = 14 := by
  decide +kernel

private def powerCode (x : Fin 16) : Nat :=
  (if x.val.testBit 0 then 1 else 0) ^^^
  (if x.val.testBit 1 then 12 else 0) ^^^
  (if x.val.testBit 2 then 15 else 0) ^^^
  (if x.val.testBit 3 then 8 else 0)

set_option maxRecDepth 10000 in
/-- The powers of selector 12 through exponent three are a binary basis.
The two companion products identify the nontrivial powers. -/
theorem selector_twelve_generates :
    (∀ i j, matMul4 (f16Mat 12) (f16Mat 12) i j = f16Mat 15 i j) ∧
    (∀ i j, matMul4 (f16Mat 12) (f16Mat 15) i j = f16Mat 8 i j) ∧
    (∀ x y : Fin 16, powerCode x = powerCode y → x = y) := by
  decide +kernel

end Matmul4x4.Proofs.TightCharacterCover
