import Matmul4x4.Proofs.CharacterCount
import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.Cap443WeightedWitness

open CharacterCount CharacterRows

def directions : Bool → Array Nat
  | false => DIRECTION_DATA
  | true => DIRECTION36_DATA

def edges : Bool → List (Nat × Nat × Fin 16)
  | false => EDGE_DATA
  | true => EDGE36_DATA

def incidences (splice : Bool) : List (Nat × Fin 16) :=
  (edges splice).flatMap fun (u, v, tag) => [((directions splice)[u]!, tag), ((directions splice)[v]!, tag)]

def supportSize (splice : Bool) (f : Fin 16) : Nat :=
  (activeKeys charBit f (directions splice).toList (incidences splice)).length

def rows (splice : Bool) (f : Fin 16) : List Nat :=
  (List.range 32).map fun i =>
    (edges splice).foldl (fun row (u, v, tag) =>
      if charBit f tag then
        let x := (directions splice)[u]!
        let y := (directions splice)[v]!
        row ^^^ (if x.testBit i then y else 0) ^^^ (if y.testBit i then x else 0)
      else row) 0

private def inverses : Bool → Array (Array Nat)
  | false => INVERSE_DATA
  | true => INVERSE36_DATA

/-- Bit mask of a linear combination of the matrix rows. -/
def combine (rs : List Nat) (coefficients : Nat) : Nat :=
  match rs with
  | [] => 0
  | r :: tail => (if coefficients.testBit 0 then r else 0) ^^^
      combine tail (coefficients / 2)

def leftInverse (splice : Bool) (f : Fin 16) : Array Nat :=
  ((inverses splice)[f.val - 1]?).getD #[]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem validData : ∀ splice : Bool,
    let ds := directions splice
    let es := edges splice
    ds.size = (if splice then 48 else 50) ∧
    es.length = (if splice then 36 else 35) ∧
    ds.toList.Nodup ∧ (es.map (fun (u, v, _) => (min u v, max u v))).Nodup ∧
    ds.toList.all (fun x => 0 < x && x < 2^32) = true ∧
    es.all (fun (u, v, tag) => u < ds.size && v < ds.size &&
      u ≠ v && tag.val ≠ 0) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checkedSupport : ∀ (splice : Bool) (f : Fin 16), f ≠ 0 → supportSize splice f = 32 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checkedInverse : ∀ (splice : Bool) (f : Fin 16), f ≠ 0 →
    (leftInverse splice f).toList.map (combine (rows splice f)) = (List.range 32).map (2 ^ ·) := by
  decide

/-- Nonnegative rational weights can all be scaled to natural numbers.
    The exact weighted support row then has equality for any such vector. -/
theorem weightedSupport (splice : Bool) (weights : List (Fin 16 × Nat))
    (nonzero : ∀ w ∈ weights, w.1 ≠ 0) :
    (weights.map (fun (f, k) => k * supportSize splice f)).sum =
      (weights.map (fun (_, k) => k * 32)).sum := by
  congr 1
  apply List.map_congr_left
  rintro ⟨f, k⟩ hw
  change k * supportSize splice f = k * 32
  rw [checkedSupport splice f (nonzero (f, k) hw)]

#print axioms validData
#print axioms checkedSupport
#print axioms checkedInverse
#print axioms weightedSupport

end Matmul4x4.Proofs.Cap443WeightedWitness
