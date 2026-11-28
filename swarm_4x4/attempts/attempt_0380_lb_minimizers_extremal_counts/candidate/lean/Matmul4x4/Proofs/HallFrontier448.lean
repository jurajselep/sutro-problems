import Matmul4x4.Proofs.HallInjection
import Matmul4x4.Proofs.ComponentHall

namespace Matmul4x4.Proofs.HallFrontier448
open Classical Matmul4x4.Spec Algebra FourUse

/-- Counters here describe the exact operands and the four-cell supply ledger. -/
structure Row where
  products : Nat
  distinct : Nat
  nonmul : Nat
  slowMul : Nat
  cancellations : Nat
  deriving DecidableEq

def arrivalRows : List Row := [
  ⟨36, 51, 46, 12, 4⟩,
  ⟨36, 51, 47, 11, 4⟩,
  ⟨37, 48, 47, 12, 1⟩,
  ⟨37, 48, 48, 11, 1⟩,
  ⟨37, 48, 47, 11, 2⟩,
  ⟨36, 52, 45, 13, 5⟩,
  ⟨36, 52, 46, 12, 5⟩,
  ⟨40, 44, 43, 11, 0⟩,
  ⟨40, 44, 44, 10, 0⟩,
  ⟨40, 44, 43, 10, 1⟩]

def componentRows : List Row := [
  ⟨37, 48, 47, 13, 0⟩,
  ⟨37, 48, 46, 14, 0⟩,
  ⟨37, 48, 48, 12, 0⟩,
  ⟨37, 48, 49, 11, 0⟩,
  ⟨37, 48, 47, 14, 0⟩,
  ⟨38, 46, 47, 11, 0⟩,
  ⟨39, 43, 47, 8, 0⟩,
  ⟨38, 47, 46, 13, 0⟩,
  ⟨38, 47, 47, 12, 0⟩,
  ⟨38, 47, 46, 12, 1⟩]

/-- The trace-level Hall budget rules out the listed arrival rows. -/
theorem arrival_false (r : Row) (hr : r ∈ arrivalRows)
    (clean mixed : Nat)
    (hc : 480 + 5*clean ≤ 4*r.distinct + 8*r.products)
    (hs : r.products ≤ 38 →
      485+5*clean ≤ 4*r.distinct+8*r.products)
    (hm : 32+2*r.distinct+mixed ≤ clean+2*(4+r.slowMul+r.nonmul+r.cancellations))
    (hp : mixed = 0 → 32+2*r.distinct ≤ clean+2*(4+r.slowMul+r.nonmul)) :
    False := by
  simp only [arrivalRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at hc hs hm hp <;> omega

/-- The exact occurrence deficit for every remaining row. The component
matching of the trace gives the inequality passed as `h`. -/
theorem component_false (r : Row) (hr : r ∈ componentRows)
    (clean : Nat)
    (hc : 480 + 5*clean ≤ 4*r.distinct + 8*r.products)
    (hs : (r.products ≤ 38 ∨ 4*r.products < 152+3*clean+(clean+3)/4) →
      485+5*clean ≤ 4*r.distinct+8*r.products)
    (h : 6*(32+r.distinct) ≤
      6*(4+r.slowMul+r.nonmul+r.cancellations) + 2*clean + 2*r.products) :
    False := by
  simp only [componentRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at hc hs h <;> omega

/-- These counter values cannot occur in a valid program, independently
of its cost, relabeling, and instruction order. -/
theorem program_arrival (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let r : Row := ⟨ws.length, SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd,
      traceNonMulQZero 0 m p.ops, traceMulQZero 4 m p.ops, cancellationReads m p.ops⟩
    r ∉ arrivalRows := by
  intro m ws r hm
  obtain ⟨clean, hc, hs, ha, hb⟩ := HallInjection.program_budget 4 p hv
  exact arrival_false r hm clean (HallInjection.mixed m p.ops)
    hc (fun h => hs (Or.inl h)) ha hb

private def singleton (representatives : Nat → Fin 32 × Option (Fin 32)) (k : Nat) : Bool :=
  (representatives k).2.isNone

private theorem componentDemand (labels : List Nat) (one : Nat → Bool) :
    (labels.map fun k => if one k then 4 else 6).sum +
      2*(labels.filter one).length = 6*labels.length := by
  induction labels with
  | nil => simp
  | cons k ks ih =>
    cases h : one k <;> simp [h] <;> omega

/-- An ordinary component supplies six local occurrence slots when it has
two distinct coordinates, and four when it has one. Forgetting the physical
labels only enlarges the slot neighborhoods. -/
theorem occurrence_budget (p : Program) (hv : ValidMatmul4x4 p)
    (labels : List Nat) (nd : labels.Nodup)
    (representatives : Nat → Fin 32 × Option (Fin 32)) (label : LinVec → Nat)
    (distinct : ∀ k ∈ labels, ∀ j, (representatives k).2 = some j →
      (representatives k).1 ≠ j) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    (∀ k ∈ labels, ∀ v ∈ ComponentHall.operandUses ws,
      (v (representatives k).1 = true ∨
        (∃ j, (representatives k).2 = some j ∧ v j = true)) → label v = k) →
    6*labels.length ≤ 2*ws.length + 2*(labels.filter (singleton representatives)).length := by
  intro ws supporting
  let one := singleton representatives
  let demand : Nat → Nat := fun k => if one k then 4 else 6
  let slots := ComponentHall.operandUses ws
  have localBound : ∀ k ∈ labels,
      demand k ≤ (slots.filter fun v => label v == k).length := by
    intro k hk
    generalize hrep : (representatives k).2 = rep
    cases rep with
    | none =>
      have hf : demand k = 4 := by simp [demand, one, singleton, hrep]
      rw [hf]
      apply Nat.le_trans (ComponentHall.singleton_slots (representatives k).1 ws ?_)
      · rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        apply List.countP_mono_left
        intro v hm hv'
        exact beq_iff_eq.mpr (supporting k hk v hm (Or.inl hv'))
      · obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
        exact ExactProducts.spans_outputs p hr hc
    | some j =>
      have hf : demand k = 6 := by simp [demand, one, singleton, hrep]
      rw [hf]
      apply Nat.le_trans (ComponentHall.program_pair_slots p hv (representatives k).1 j
        (distinct k hk j hrep))
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro v hm hv'
      apply beq_iff_eq.mpr
      apply supporting k hk v hm
      rcases Bool.or_eq_true_iff.mp hv' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨j,hrep,h⟩
  have hpool := ComponentHall.pooled_slots label demand labels slots nd localBound
  have hlen := ComponentHall.operandUses_length ws
  have hd := componentDemand labels one
  change (labels.map demand).sum + 2*(labels.filter one).length = _ at hd
  change slots.length = 2*ws.length at hlen
  change 6*labels.length ≤ 2*ws.length + 2*(labels.filter one).length
  omega

end Matmul4x4.Proofs.HallFrontier448
