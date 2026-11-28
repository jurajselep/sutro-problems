"""Build a Lean replay of the explicit witness using the cached character definition."""
from pathlib import Path
from weighted_probe import witness

out = Path(__file__).with_name("WeightedWitness.lean")
data = []
for products in (36, 37, 38):
    directions, edges = witness(40 - products)
    data.append(f"private def directions{products} : Array Nat := #{directions}")
    data.append(f"private def edges{products} : List (Nat × Nat × Fin 16) := {edges}")
out.write_text("""import Matmul4x4.Proofs.CharacterRows

open Matmul4x4.Proofs.CharacterRows
namespace WeightedWitness

abbrev Edge := Nat × Nat × Fin 16

""" + "\n\n".join(data) + "\n\n" + """
private def selected (edges : List Edge) (f : Fin 16) : List Edge :=
  edges.filter (fun (_, _, tag) => charBit f tag)

private def active (edges : List Edge) (f : Fin 16) : List Nat :=
  ((selected edges f).flatMap (fun (u,v,_) => [u,v])).eraseDups

private def matrix (directions : Array Nat) (edges : List Edge) (f : Fin 16) : List Nat :=
  (List.range 32).map fun i =>
    (selected edges f).foldl (fun row (u,v,_) =>
      let x := directions[u]!
      let y := directions[v]!
      row ^^^ (if x.testBit i then y else 0) ^^^ (if y.testBit i then x else 0)) 0

private def rankAux : Nat → List Nat → Nat
  | 0, _ => 0
  | i+1, rows =>
    match rows.find? (fun row => row.testBit i) with
    | none => rankAux i rows
    | some pivot =>
      1 + rankAux i (rows.map (fun row => if row.testBit i then row ^^^ pivot else row))

private def checks (directions : Array Nat) (edges : List Edge) (f : Nat) : Bool :=
  let char : Fin 16 := ⟨f % 16, Nat.mod_lt _ (by decide)⟩
  (active edges char).length == 32 &&
    rankAux 32 ((active edges char).map (fun u => directions[u]!)) == 32 &&
    rankAux 32 (matrix directions edges char) == 32

private def good (directions : Array Nat) (edges : List Edge) (products distinct : Nat) :
    Bool :=
  directions.size == distinct && directions.toList.eraseDups.length == distinct &&
    edges.length == products && edges.length == edges.eraseDups.length &&
    ((List.range 15).map (· + 1)).all (checks directions edges)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked :
    good directions36 edges36 36 48 = true ∧
    good directions37 edges37 37 46 = true ∧
    good directions38 edges38 38 44 = true := by
  decide

/-- Clearing denominators gives natural weights. If each selected count (or
    rank) is 32, every such weighted rank inequality attains equality. -/
theorem weightedEquality (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, x.2 = 32) :
    (xs.map (fun (weight,count) => weight * count)).sum =
      32 * (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), Nat.mul_comm 32, Nat.add_mul,
      ih (fun y hy => h y (by simp [hy]))]

#print axioms checked
#print axioms weightedEquality
end WeightedWitness
""")
