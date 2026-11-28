import Matmul4x4.Proofs.CharacterRows

open Matmul4x4.Proofs.CharacterRows
namespace WeightedWitness

abbrev Edge := Nat × Nat × Fin 16

private def directions36 : Array Nat := #[1, 2, 4, 8, 5, 10, 16, 32, 64, 128, 256, 512, 1024, 2048, 1280, 2560, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 327680, 655360, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 83886080, 167772160, 268435456, 536870912, 1073741824, 2147483648, 16843009, 33686018, 67372036, 134744072, 269488144, 538976288, 1077952576, 2155905152]

private def edges36 : List (Nat × Nat × Fin 16) := [(0, 1, 1), (2, 3, 2), (4, 5, 3), (6, 7, 1), (7, 8, 2), (8, 9, 3), (9, 6, 2), (10, 11, 4), (12, 13, 8), (14, 15, 12), (16, 17, 4), (17, 18, 8), (18, 19, 12), (19, 16, 8), (20, 21, 5), (22, 23, 10), (24, 25, 15), (26, 27, 5), (27, 28, 10), (28, 29, 15), (29, 26, 10), (30, 31, 6), (32, 33, 11), (34, 35, 13), (36, 37, 6), (37, 38, 11), (38, 39, 13), (39, 36, 11), (40, 41, 7), (41, 42, 9), (42, 43, 14), (43, 40, 9), (44, 45, 7), (45, 46, 9), (46, 47, 14), (47, 44, 9)]

private def directions37 : Array Nat := #[1, 2, 4, 8, 5, 10, 16, 32, 64, 128, 256, 512, 1024, 2048, 1280, 2560, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 327680, 655360, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 16843009, 33686018, 67372036, 134744072, 269488144, 538976288, 1077952576, 2155905152]

private def edges37 : List (Nat × Nat × Fin 16) := [(0, 1, 1), (2, 3, 2), (4, 5, 3), (6, 7, 1), (7, 8, 2), (8, 9, 3), (9, 6, 2), (10, 11, 4), (12, 13, 8), (14, 15, 12), (16, 17, 4), (17, 18, 8), (18, 19, 12), (19, 16, 8), (20, 21, 5), (22, 23, 10), (24, 25, 15), (26, 27, 5), (27, 28, 10), (28, 29, 15), (29, 26, 10), (30, 31, 6), (31, 32, 11), (32, 33, 13), (33, 30, 11), (34, 35, 6), (35, 36, 11), (36, 37, 13), (37, 34, 11), (38, 39, 7), (39, 40, 9), (40, 41, 14), (41, 38, 9), (42, 43, 7), (43, 44, 9), (44, 45, 14), (45, 42, 9)]

private def directions38 : Array Nat := #[1, 2, 4, 8, 5, 10, 16, 32, 64, 128, 256, 512, 1024, 2048, 1280, 2560, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 16843009, 33686018, 67372036, 134744072, 269488144, 538976288, 1077952576, 2155905152]

private def edges38 : List (Nat × Nat × Fin 16) := [(0, 1, 1), (2, 3, 2), (4, 5, 3), (6, 7, 1), (7, 8, 2), (8, 9, 3), (9, 6, 2), (10, 11, 4), (12, 13, 8), (14, 15, 12), (16, 17, 4), (17, 18, 8), (18, 19, 12), (19, 16, 8), (20, 21, 5), (21, 22, 10), (22, 23, 15), (23, 20, 10), (24, 25, 5), (25, 26, 10), (26, 27, 15), (27, 24, 10), (28, 29, 6), (29, 30, 11), (30, 31, 13), (31, 28, 11), (32, 33, 6), (33, 34, 11), (34, 35, 13), (35, 32, 11), (36, 37, 7), (37, 38, 9), (38, 39, 14), (39, 36, 9), (40, 41, 7), (41, 42, 9), (42, 43, 14), (43, 40, 9)]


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
