import Matmul4x4.Proofs.MixedSupply

namespace Matmul4x4.Proofs.MixedSupplyRows
open Classical Matmul4x4.Spec Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.CopyCharge Matmul4x4.Proofs

structure Row where
  products : Nat
  directions : Nat
  supply : Nat
  cancellations : Nat
  deriving DecidableEq

/-- Deduplicated counter combinations with an arrival deficit in the archives. -/
def rejected : List Row := [
  ⟨36, 50, 62, 4⟩,
  ⟨36, 50, 63, 3⟩,
  ⟨36, 50, 63, 4⟩,
  ⟨36, 50, 64, 2⟩,
  ⟨36, 51, 62, 4⟩,
  ⟨36, 51, 62, 5⟩,
  ⟨36, 51, 63, 4⟩,
  ⟨36, 51, 64, 3⟩,
  ⟨36, 52, 62, 5⟩,
  ⟨36, 52, 63, 5⟩,
  ⟨36, 52, 64, 4⟩,
  ⟨37, 48, 62, 2⟩,
  ⟨37, 48, 63, 1⟩,
  ⟨37, 49, 62, 3⟩,
  ⟨37, 49, 63, 2⟩,
  ⟨37, 50, 60, 5⟩,
  ⟨37, 50, 61, 4⟩,
  ⟨37, 50, 62, 3⟩,
  ⟨37, 50, 62, 4⟩,
  ⟨37, 51, 60, 6⟩,
  ⟨37, 51, 61, 5⟩,
  ⟨37, 51, 62, 4⟩,
  ⟨38, 46, 58, 3⟩,
  ⟨38, 46, 59, 2⟩,
  ⟨38, 46, 60, 1⟩,
  ⟨38, 46, 61, 0⟩,
  ⟨38, 46, 61, 1⟩,
  ⟨38, 47, 60, 1⟩,
  ⟨38, 48, 58, 5⟩,
  ⟨38, 48, 59, 4⟩,
  ⟨38, 48, 60, 3⟩,
  ⟨38, 48, 61, 2⟩,
  ⟨38, 48, 62, 1⟩,
  ⟨38, 49, 58, 6⟩,
  ⟨38, 49, 59, 5⟩,
  ⟨38, 49, 60, 4⟩,
  ⟨38, 49, 61, 3⟩,
  ⟨38, 49, 62, 2⟩,
  ⟨40, 43, 57, 1⟩,
  ⟨40, 44, 57, 1⟩,
  ⟨40, 44, 58, 0⟩
]

/-- Counter combinations that pass the arrival graph in the archives. -/
def remaining : List Row := [
  ⟨35, 52, 66, 3⟩,
  ⟨35, 52, 67, 3⟩,
  ⟨35, 52, 68, 2⟩,
  ⟨36, 50, 64, 3⟩,
  ⟨36, 50, 65, 2⟩,
  ⟨36, 50, 65, 3⟩,
  ⟨36, 50, 66, 1⟩,
  ⟨36, 50, 66, 2⟩,
  ⟨36, 50, 67, 1⟩,
  ⟨36, 50, 68, 0⟩,
  ⟨36, 51, 63, 5⟩,
  ⟨36, 51, 64, 4⟩,
  ⟨36, 51, 65, 3⟩,
  ⟨36, 51, 65, 4⟩,
  ⟨36, 51, 66, 2⟩,
  ⟨36, 51, 66, 3⟩,
  ⟨36, 51, 67, 2⟩,
  ⟨36, 51, 68, 1⟩,
  ⟨36, 52, 64, 5⟩,
  ⟨36, 52, 65, 4⟩,
  ⟨36, 52, 66, 3⟩,
  ⟨36, 52, 67, 3⟩,
  ⟨36, 52, 68, 2⟩,
  ⟨37, 48, 64, 0⟩,
  ⟨37, 48, 65, 0⟩,
  ⟨37, 49, 64, 1⟩,
  ⟨37, 49, 65, 1⟩,
  ⟨37, 49, 66, 0⟩,
  ⟨37, 50, 63, 3⟩,
  ⟨37, 50, 64, 2⟩,
  ⟨38, 46, 62, 0⟩,
  ⟨38, 47, 62, 1⟩,
  ⟨38, 47, 63, 0⟩,
  ⟨38, 48, 62, 2⟩,
  ⟨38, 48, 63, 1⟩,
  ⟨38, 48, 64, 0⟩,
  ⟨39, 43, 59, 0⟩,
  ⟨39, 44, 59, 1⟩,
  ⟨39, 44, 60, 0⟩,
  ⟨40, 43, 58, 0⟩,
  ⟨40, 43, 59, 0⟩
]

def compatible (r : Row) (clean mixed : Nat) : Prop :=
  480 + 5*clean ≤ 4*r.directions + 8*r.products ∧
  ((r.products ≤ 38 ∨ 4*r.products < 152+3*clean+(clean+3)/4) →
    485 + 5*clean ≤ 4*r.directions + 8*r.products) ∧
  32+2*r.directions+mixed ≤ clean+2*(r.supply+r.cancellations) ∧
  32+2*r.directions+mixed ≤ clean+2*(r.supply+(2^mixed-1))

private instance (r : Row) (c b : Nat) : Decidable (compatible r c b) := by
  unfold compatible
  infer_instance

private theorem boundsCheck : rejected.all (fun r =>
    decide (4*r.directions + 8*r.products < 645 ∧ r.supply + r.cancellations < 100)) = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem replay :
    rejected.all (fun r => (List.range 33).all (fun c =>
      (List.range (c + 2*(r.supply + r.cancellations) - (32 + 2*r.directions) + 1)).all
        (fun b => decide (¬ compatible r c b)))) = true := by
  decide

private theorem impossible (r : Row) (hr : r ∈ rejected) (c b : Nat)
    (h : compatible r c b) : False := by
  have bounds := of_decide_eq_true (List.all_eq_true.mp boundsCheck r hr)
  have hc : c ∈ List.range 33 := List.mem_range.mpr (by have := h.1; omega)
  have hb : b ∈ List.range (c + 2*(r.supply + r.cancellations) - (32 + 2*r.directions) + 1) :=
    List.mem_range.mpr (by have := h.2.2.1; omega)
  exact (of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp replay r hr) c hc) b hb)) h

/-- Each listed counter combination is impossible for a valid trace,
    independent of instruction order or source-address assignments. -/
theorem program_excludes (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let r : Row := ⟨ws.length, SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd,
      4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops, cancellationReads m p.ops⟩
    r ∉ rejected := by
  intro m ws r hrow
  obtain ⟨c, hfreq, hvis, hmask, hraw⟩ := MixedSupply.program_budget 4 p hv
  exact impossible r hrow c (MixedSupply.mixed m p.ops) ⟨hfreq, hvis, hraw, hmask⟩

/-- The pooled exact operand slot condition from the component ledger. -/
def componentBudget (r : Row) (clean mixed : Nat) : Prop :=
  6*(32+r.directions) ≤
    6*(r.supply+min r.cancellations (2^mixed-1)) + 2*clean + 2*r.products

/-- Converting a component partition and its disjoint supplies to the row
inequality requires only the four ledger bounds. -/
theorem componentBudget_of_ledger (r : Row) (clean mixed kept merges touched singles : Nat)
    (partition : kept + merges + touched = 32)
    (reservation : r.directions + merges + touched ≤
      r.supply + min r.cancellations (2^mixed-1))
    (singleton_bound : singles ≤ clean)
    (exact_slots : 6*kept ≤ 2*r.products + 2*singles) :
    componentBudget r clean mixed := by
  unfold componentBudget
  omega

private instance (r : Row) (c b : Nat) : Decidable (componentBudget r c b) := by
  unfold componentBudget
  infer_instance

private theorem remainingBounds : remaining.all (fun r =>
    decide (4*r.directions + 8*r.products < 645)) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem remainingReplay :
    remaining.all (fun r => (List.range 33).all (fun c =>
      (List.range (c + 2*(r.supply + r.cancellations) - (32 + 2*r.directions) + 1)).all
        (fun b => decide (¬ (compatible r c b ∧ componentBudget r c b))))) = true := by
  decide

/-- The remaining archived counter combinations contradict the component
slot inequality with the same clean count and mixed count. -/
theorem remaining_impossible (r : Row) (hr : r ∈ remaining) (c b : Nat)
    (h : compatible r c b) (hcpt : componentBudget r c b) : False := by
  have bounds := of_decide_eq_true (List.all_eq_true.mp remainingBounds r hr)
  have hc : c ∈ List.range 33 := List.mem_range.mpr (by have := h.1; omega)
  have hb : b ∈ List.range (c + 2*(r.supply + r.cancellations) - (32 + 2*r.directions) + 1) :=
    List.mem_range.mpr (by have := h.2.2.1; omega)
  exact (of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp remainingReplay r hr) c hc) b hb))
    ⟨h,hcpt⟩

end Matmul4x4.Proofs.MixedSupplyRows
