import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.PrincipalPfaffianProbe

set_option maxRecDepth 4096

/-- Multiply in GF(2)[w]/(w²+w+1), encoded by the two coefficients. -/
def mul4 (a b : Nat) : Nat :=
  (if b &&& 1 != 0 then a else 0) ^^^
  (if b &&& 2 != 0 then (a <<< 1) ^^^ (if a &&& 2 != 0 then 7 else 0) else 0)

structure Edge where
  vertices : Nat
  weight : Nat

structure Term where
  vertices : Nat
  degree : Nat
  value : Nat

/-- Enumerate the matching monomials, keeping collisions of vertex masks so that
the Pfaffian of an induced subgraph is their XOR in characteristic two. -/
def matchingTerms : List Edge → List Term
  | [] => [⟨0, 0, 1⟩]
  | e :: es =>
    let terms := matchingTerms es
    terms ++ (terms.filterMap fun t =>
      if e.vertices &&& t.vertices == 0 then
        some ⟨e.vertices ||| t.vertices, t.degree + 1, mul4 e.weight t.value⟩
      else none)

def coefficient (terms : List Term) (vertices degree : Nat) : Nat :=
  match terms with
  | [] => 0
  | t :: tail =>
    let rest := coefficient tail vertices degree
    if t.vertices == vertices && t.degree == degree then t.value ^^^ rest else rest

def capacity (terms : List Term) : Nat :=
  ((terms.filter fun t => coefficient terms t.vertices t.degree != 0).map Term.degree).foldr
    max 0

private theorem witness_of_nonzero {ts : List Term} {v d : Nat}
    (h : coefficient ts v d ≠ 0) :
    ∃ t ∈ ts, t.vertices = v ∧ t.degree = d := by
  induction ts with
  | nil => exact False.elim (h rfl)
  | cons t ts ih =>
    by_cases hv : t.vertices = v
    · by_cases hd : t.degree = d
      · exact ⟨t, by simp, hv, hd⟩
      · have ht : coefficient ts v d ≠ 0 := by simpa [coefficient, hv, hd] using h
        obtain ⟨s, hs, he, hd'⟩ := ih ht
        exact ⟨s, List.mem_cons_of_mem _ hs, he, hd'⟩
    · have ht : coefficient ts v d ≠ 0 := by simpa [coefficient, hv] using h
      obtain ⟨s, hs, he, hd⟩ := ih ht
      exact ⟨s, List.mem_cons_of_mem _ hs, he, hd⟩

private theorem le_foldr_max {d : Nat} {ds : List Nat} (h : d ∈ ds) :
    d ≤ ds.foldr max 0 := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst x
      exact Nat.le_max_left d (xs.foldr max 0)
    · exact Nat.le_trans (ih mem) (Nat.le_max_right x (xs.foldr max 0))

theorem degree_le_capacity {ts : List Term} {v d : Nat}
    (h : coefficient ts v d ≠ 0) : d ≤ capacity ts := by
  obtain ⟨t, ht, hv, hd⟩ := witness_of_nonzero h
  apply le_foldr_max
  apply List.mem_map.mpr
  refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, hd⟩
  simp [hv, hd, h]

/-- Every nonzero choice of induced subgraph coefficients spends at most the
sum of the component capacities. -/
theorem sum_degree_le_capacity (choices : List (List Term × Nat × Nat))
    (h : ∀ c ∈ choices, coefficient c.1 c.2.1 c.2.2 ≠ 0) :
    (choices.map (fun c => c.2.2)).sum ≤ (choices.map (fun c => capacity c.1)).sum := by
  induction choices with
  | nil => simp
  | cons c cs ih =>
    have head := degree_le_capacity (h c (by simp))
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons]
    omega

private def edge (i j t : Nat) : Edge :=
  ⟨(1 <<< i) ||| (1 <<< j),
   ((if t &&& 1 != 0 then 2 else 0) ^^^ (if t &&& 2 != 0 then 1 else 0))⟩

private def archivedComponents : List (List Edge) := [
  [edge 0 1 3],
  [edge 0 1 5],
  [edge 0 1 9],
  [edge 0 1 9],
  [edge 0 1 14],
  [edge 0 1 14],
  [edge 0 1 15],
  [edge 0 1 15],
  [edge 0 1 1, edge 0 3 3, edge 1 2 2, edge 2 3 1],
  [edge 0 1 1, edge 0 3 11, edge 1 2 10, edge 2 3 1],
  [edge 0 1 2, edge 0 3 7, edge 1 2 5, edge 2 3 2],
  [edge 0 1 4, edge 0 3 12, edge 1 2 8, edge 2 3 4],
  [edge 0 1 4, edge 0 3 12, edge 1 2 8, edge 2 3 4],
  [edge 0 1 6, edge 0 5 8, edge 1 2 11, edge 2 3 6, edge 3 4 13, edge 4 5 6],
  [edge 0 1 7, edge 0 3 13, edge 1 2 10, edge 2 3 7],
]

theorem archived_component_capacities :
    (archivedComponents.map (fun es => capacity (matchingTerms es))) =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 1] := by decide

private def archivedTerms := archivedComponents.map matchingTerms

theorem archived_choices_bound (choices : List (List Term × Nat × Nat))
    (components : choices.map Prod.fst = archivedTerms)
    (h : ∀ c ∈ choices, coefficient c.1 c.2.1 c.2.2 ≠ 0) :
    (choices.map (fun c => c.2.2)).sum ≤ 15 := by
  have bound := sum_degree_le_capacity choices h
  have caps : (choices.map (fun c => capacity c.1)).sum = 15 := by
    change ((choices.map (capacity ∘ Prod.fst)).sum) = 15
    rw [← List.map_map, components]
    unfold archivedTerms
    change ((archivedComponents.map (fun es => capacity (matchingTerms es))).sum) = 15
    rw [archived_component_capacities]
    decide
  omega

theorem archived_order32_has_zero (choices : List (List Term × Nat × Nat))
    (components : choices.map Prod.fst = archivedTerms)
    (degree : (choices.map (fun c => c.2.2)).sum = 16) :
    ∃ c ∈ choices, coefficient c.1 c.2.1 c.2.2 = 0 := by
  by_cases hz : ∃ c ∈ choices, coefficient c.1 c.2.1 c.2.2 = 0
  · exact hz
  · have bound := archived_choices_bound choices components
      (fun c hc zero => hz ⟨c, hc, zero⟩)
    omega

/-- One of the four identical bipartite blocks of the classical pencil. -/
private def targetBlock : List Edge :=
  let tags := [[1, 8, 4, 2], [2, 9, 12, 6], [4, 2, 9, 12], [8, 4, 2, 9]]
  (List.range 4).flatMap fun i =>
    (List.range 4).map fun j => edge i (4 + j) ((tags[i]!)[j]!)

theorem target_block_nonzero :
    coefficient (matchingTerms targetBlock) 255 4 ≠ 0 := by decide

end Matmul4x4.Proofs.PrincipalPfaffianProbe
