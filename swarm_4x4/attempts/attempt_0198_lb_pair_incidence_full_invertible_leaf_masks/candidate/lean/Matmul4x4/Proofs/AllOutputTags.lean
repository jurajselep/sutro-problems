import Matmul4x4.Proofs.LeafContraction
import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.AllOutputTags
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterIntersection

abbrev Matrix4 := Fin 4 → Fin 4 → Bool
def rowIndex (s : Fin 16) : Fin 4 := ⟨s.val/4, by omega⟩
def colIndex (s : Fin 16) : Fin 4 := ⟨s.val%4, by omega⟩

structure Product where
  u : LinVec
  v : LinVec
  coefficients : Fin 16 → Bool

def visible (A : Matrix4) (r : Product) : Bool :=
  parity (finList 16) (fun s => A (rowIndex s) (colIndex s) && r.coefficients s)

def image (A : Matrix4) (rows : List Product) : QuadForm :=
  fun i j => parity rows (fun r => visible A r && wedge r.u r.v i j)

private def tagRows : List (LinVec × LinVec) → (Fin 16 → Nat) → List Product
  | [], _ => []
  | w::ws, masks => ⟨w.1,w.2,fun s => masks s % 2 == 1⟩ :: tagRows ws (fun s => masks s / 2)

private theorem maps (ws : List (LinVec × LinVec)) (masks : Fin 16 → Nat) :
    (tagRows ws masks).map (fun r => (r.u,r.v)) = ws := by
  induction ws generalizing masks with
  | nil => rfl
  | cons w ws ih => simp [tagRows,ih]

private theorem column (ws : List (LinVec × LinVec)) (masks : Fin 16 → Nat) (s : Fin 16) (i j : Fin 32) :
    parity (tagRows ws masks) (fun r => r.coefficients s && wedge r.u r.v i j) =
    comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) (masks s) i j := by
  induction ws generalizing masks with
  | nil => rfl
  | cons w ws ih =>
    simp only [tagRows,parity_cons,List.map_cons,comb,ih]
    cases h : masks s % 2 == 1 <;> simp [h,quadXorMod,qAdd,false_bxor]

private theorem matrix_entry (A : Matrix4) (i j : Fin 32) :
    omegaMat4 A i j = parity (finList 16)
        (fun s => A (rowIndex s) (colIndex s) && cOut (rowIndex s) (colIndex s) i j) := by
  unfold omegaMat4
  generalize finList 16 = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,qAdd,qScale,parity_cons,ih,rowIndex,colIndex]

/-- All 65,536 binary output combinations use the very same sixteen-bit
coefficient assignment on the physical products of the given program. -/
theorem program_expansion (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rows : List Product,
      rows.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ A : Matrix4, image A rows=omegaMat4 A := by
  obtain ⟨_,_,_,m,c,run,col⟩ := TierDecomp.unpack_valid p hv
  let ws := FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  let masks (s : Fin 16) := (ExactProducts.spans_outputs p run col (rowIndex s) (colIndex s)).choose
  have hit (s : Fin 16) := (ExactProducts.spans_outputs p run col (rowIndex s) (colIndex s)).choose_spec.2
  let rows := tagRows ws masks
  refine ⟨rows,maps ws masks,?_⟩
  intro A
  funext i j
  rw [matrix_entry]
  unfold image visible
  simp only [←parity_and]
  rw [parity_swap]
  apply parity_congr
  intro s _
  have point := congrFun (congrFun (hit s) i) j
  have bit := column ws masks s i j
  change _ = cOut (rowIndex s) (colIndex s) i j at point
  cases A (rowIndex s) (colIndex s)
  · simp
  · simpa only [Bool.true_and] using bit.trans point

end Matmul4x4.Proofs.AllOutputTags
