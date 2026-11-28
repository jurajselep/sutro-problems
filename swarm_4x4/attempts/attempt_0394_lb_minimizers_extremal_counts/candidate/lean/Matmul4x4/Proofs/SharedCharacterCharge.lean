import Matmul4x4.Proofs.NearTwinLeaves
import Matmul4x4.Proofs.SlotComponentRank

namespace Matmul4x4.Proofs.SharedCharacterCharge

open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open SharedImageLeaf TaggedAdjacency PhysicalCharacterBudget SlotComponentRank

/-- Read a component certificate and the failed-leaf list on the same
selected adjacency. At a certified twin character, charge at most one failure. -/
theorem character_charge [DecidableEq LinVec] (rows : List Row) (ks : List LinVec)
    (cover : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks)
    (f : Fin 16) (hf : 0 < f.val)
    (expansion : selected f rows = omegaMat4 (f16Mat f))
    (rank count branch : Nat)
    (width : ImageWidth (adjacency (active rows f ks) f rows) rank)
    (region z : Fin count → Cube (active rows f ks).length)
    (pivot : Fin count → Fin (active rows f ks).length)
    (block : ∀ j, ComponentWitness (adjacency (active rows f ks) f rows)
      (region j) (z j) (pivot j))
    (disjoint : ∀ j k, j ≠ k → ∀ i, region j i = true → region k i = false)
    (failed : List (Fin (active rows f ks).length))
    (nd : failed.Nodup)
    (miss : ∀ i ∈ failed, MissedLeaf (active rows f ks) f rows i)
    (capacity : failed.length ≤ (2 + branch) * count) :
    rank + count ≤ (active rows f ks).length ∧
    failed.length ≤ (2 + branch) * ((active rows f ks).length - rank) ∧
    ((active rows f ks).length = 33 →
      NearTwinLeaves.HasTwinLeaves (active rows f ks) rows f → failed.length ≤ 1) := by
  have charge := component_rank_charge _ width region z pivot block disjoint
  have count_le : count ≤ (active rows f ks).length - rank := by omega
  exact ⟨charge, (Nat.le_trans capacity (Nat.mul_le_mul_left _ count_le)),
    fun len twins => NearTwinLeaves.physical_budget_of_twins _ len f hf rows expansion
      (active_cover rows f ks cover) twins failed nd miss⟩

/-- Distinct leaf pivots whose matching leaves are outside the pivot set
charge independent null directions, even if several share a neighbor. -/
theorem paired_leaf_rank [DecidableEq LinVec] (ks : List LinVec) (rows : List Row)
    (f : Fin 16) (rank k : Nat) (pivot anchor : Fin k → Fin ks.length)
    (distinct : Function.Injective pivot)
    (outside : ∀ i j, pivot i ≠ anchor j)
    (same : ∀ i j, adjacency ks f rows (pivot i) j = adjacency ks f rows (anchor i) j)
    (width : ImageWidth (adjacency ks f rows) rank) : rank + k ≤ ks.length := by
  obtain ⟨lift, read, right⟩ := width
  let mark (i : Fin ks.length) (j : Fin k) := (pivot j == i) || (anchor j == i)
  refine dimension_charge _ read lift right mark pivot ?_ ?_
  · intro i j
    simp only [mark, Bool.beq_eq_decide_eq, decide_eq_false (Ne.symm (outside i j)),
      Bool.or_false]
    congr 1
    exact propext ⟨fun h => (distinct h).symm, fun h => congrArg pivot h.symm⟩
  · intro j
    apply kernel_of_paired_neighbors
    intro i
    have equal : adjacency ks f rows i (pivot j) = adjacency ks f rows i (anchor j) :=
      (symmetric ks f rows _ _).trans ((same j i).trans (symmetric ks f rows _ _))
    cases h : adjacency ks f rows i (pivot j)
    · left
      intro l
      dsimp only [mark]
      have ha : adjacency ks f rows i (anchor j) = false := equal.symm.trans h
      by_cases hp : l = pivot j
      · simp [hp, h]
      by_cases hl : l = anchor j
      · simp [hl, ha]
      simp [Bool.beq_eq_decide_eq, Ne.symm hp, Ne.symm hl]
    · right
      refine ⟨pivot j, anchor j, outside j j, ?_⟩
      intro l
      dsimp only [mark]
      have ha : adjacency ks f rows i (anchor j) = true := equal.symm.trans h
      by_cases hp : l = pivot j
      · simp [hp, h]
      by_cases hl : l = anchor j
      · simp [hl, ha]
      simp [Bool.beq_eq_decide_eq, Ne.symm hp, Ne.symm hl]

/-- A single exact-product tagging is available for both the per-character
component charge and the twin-leaf branch budget. -/
theorem program_tagging [DecidableEq LinVec] (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rows : List Row, rows.map (fun r => (r.u, r.v)) =
        FourUse.collectEssMulWedgesExact
          (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
      ∀ (ks : List LinVec), (∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks) →
        ∀ (f : Fin 16), 0 < f.val →
        ImageWidth (adjacency (active rows f ks) f rows) 32 := by
  obtain ⟨rows, operands, expansion, _⟩ := program_component_charge p hv
  exact ⟨rows, operands, expansion,
    fun ks cover f hf => active_image_width rows ks cover f hf (expansion f)⟩

end Matmul4x4.Proofs.SharedCharacterCharge
