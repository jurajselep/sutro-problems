import Matmul4x4.Proofs.AllOutputTags

namespace Matmul4x4.Proofs.AllPencilTags
open Matmul4x4.Spec Algebra Pigeonhole CharacterIntersection AllOutputTags
abbrev F := Fin 16

def pack (a b c d : Bool) : F := ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,
    by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def combine (f : F) (a b c d : Bool) := CharacterRows.charBit f (pack a b c d)

private theorem zero : ∀ f, combine f false false false false=false := by decide
private theorem scale : ∀ f a b c d v, (combine f a b c d && v) =
    combine f (a&&v) (b&&v) (c&&v) (d&&v) := by decide
private theorem add : ∀ f a b c d u v w z, bxor (combine f a b c d) (combine f u v w z) =
    combine f (bxor a u) (bxor b v) (bxor c w) (bxor d z) := by decide

private theorem parity_combine {X : Type} (xs : List X) (f : F) (a b c d v : X → Bool) :
    parity xs (fun x => combine f (a x) (b x) (c x) (d x) && v x) =
    combine f (parity xs (fun x => a x && v x)) (parity xs (fun x => b x && v x))
      (parity xs (fun x => c x && v x)) (parity xs (fun x => d x && v x)) := by
  induction xs with
  | nil => exact (zero f).symm
  | cons x xs ih => simp only [parity_cons]; rw [ih,scale,add]

def basisForm (A : Fin 4 → Matrix4) (f : F) : Matrix4 :=
  fun i j => combine f (A 0 i j) (A 1 i j) (A 2 i j) (A 3 i j)

def projected (A : Fin 4 → Matrix4) (r : Product) : CharacterRows.Row :=
  ⟨r.u,r.v,pack (visible (A 0) r) (visible (A 1) r) (visible (A 2) r) (visible (A 3) r)⟩

theorem visible_projected (A : Fin 4 → Matrix4) (f : F) (r : Product) :
    CharacterRows.charBit f (projected A r).tag=visible (basisForm A f) r :=
  (parity_combine (finList 16) f _ _ _ _ _).symm

theorem project_image (A : Fin 4 → Matrix4) (f : F) (rs : List Product) :
    CharacterRows.selected f (rs.map (projected A)) = image (basisForm A f) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    funext i j
    simp only [List.map_cons,CharacterRows.selected,visible_projected,ih]
    change (if visible (basisForm A f) r then qAdd (wedge r.u r.v) _ else _) i j =
      bxor (visible (basisForm A f) r && wedge r.u r.v i j) _
    cases h : visible (basisForm A f) r <;> simp [h,qAdd,false_bxor,image,parity]

/-- A single program supplies one shared set of sixteen-bit tags for every field pencil.
A pencil changes only the four-bit projection of these fixed tags. -/
theorem all_pencils (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Product, rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (A : Fin 4 → Matrix4) (f : F),
        CharacterRows.selected f (rs.map (projected A)) = omegaMat4 (basisForm A f) := by
  obtain ⟨rs,hp,he⟩ := program_expansion p hv
  exact ⟨rs,hp,fun A f => (project_image A f rs).trans (he _)⟩

def leftBasis (S : Matrix4) (k : Fin 4) : Matrix4 :=
  matMul4 S (f16Mat ([1,2,4,8] : List F)[k.val]!)

private def evalRow (a b c d : Bool) (B : Matrix4) (j : Fin 4) : Bool :=
  bxor (bxor (a && B 0 j) (b && B 1 j)) (bxor (c && B 2 j) (d && B 3 j))

private theorem multiply_table : ∀ (f : F) (j : Fin 4) (a b c d : Bool),
    combine f (evalRow a b c d (f16Mat 1) j) (evalRow a b c d (f16Mat 2) j)
        (evalRow a b c d (f16Mat 4) j) (evalRow a b c d (f16Mat 8) j) =
      evalRow a b c d (f16Mat f) j := by decide

theorem left_basis_form (S : Matrix4) (f : F) :
    basisForm (leftBasis S) f = matMul4 S (f16Mat f) := by
  funext i j
  exact multiply_table f j (S i 0) (S i 1) (S i 2) (S i 3)

/-- Every left coset of the field matrices is represented by the projections
of one global tag per physical product, on the original operand directions. -/
theorem program_left_pencils (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Product, rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (S : Matrix4) (f : F), CharacterRows.selected f (rs.map (projected (leftBasis S))) =
        omegaMat4 (matMul4 S (f16Mat f)) := by
  obtain ⟨rs,hp,he⟩ := all_pencils p hv
  exact ⟨rs,hp,fun S f => (he _ _).trans (congrArg omegaMat4 (left_basis_form S f))⟩

end Matmul4x4.Proofs.AllPencilTags
