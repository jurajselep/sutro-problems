import Matmul4x4.Proofs.ReentryEscrow

namespace Matmul4x4.Proofs.ReentryEscrow

/-- Inspect the pre-write cut. A cut is bad if the operand has already
appeared cheaply, is absent, and is still needed by an exact product. -/
def badCut : Bool → Bool → List Event → Bool
  | _, _, [] => false
  | seen, cheap, e :: es =>
      (seen && !cheap && (e :: es).any Event.demand) ||
        badCut (seen || e.cheapAfter) e.cheapAfter es

private def pending : Status → Bool
  | .lost | .restored => true
  | _ => false

private def everCheap : Status → Bool
  | .cold => false
  | _ => true

private theorem missing_no_demand (es : List Event)
    (h : badCut true false es = false) : es.any Event.demand = false := by
  cases es with
  | nil => rfl
  | cons e es =>
    change ((e :: es).any Event.demand || badCut true e.cheapAfter es) = false at h
    simp at h
    simpa using h.1

private theorem zero_charge_aux (s : Status) (es : List Event) :
    charges s es = 0 ↔
      ((pending s && es.any Event.demand) || badCut (everCheap s) s.cheap es) = false := by
  induction es generalizing s with
  | nil => cases s <;> simp [charges, pending, badCut]
  | cons e es ih =>
    rw [charges, Nat.add_eq_zero_iff, ih]
    rcases e with ⟨a, d, t⟩
    cases s <;> cases a <;> cases d <;>
      simp [Status.charge, Status.next, Status.cheap, pending, everCheap, badCut,
        List.any_cons]
    all_goals
      intro h
      simpa using missing_no_demand es h

/-- The zero-total-debit constraint is exactly a continuous-residency test
from first cheap appearance through the last exact demand. In particular,
repairing a gap before the next read still incurs a debit. -/
theorem zero_charge_iff_no_bad_cut (initiallyCheap : Bool) (es : List Event) :
    charges (startStatus initiallyCheap) es = 0 ↔
      badCut initiallyCheap initiallyCheap es = false := by
  cases initiallyCheap with
  | false => simpa [startStatus, pending, everCheap, Status.cheap] using zero_charge_aux .cold es
  | true => simpa [startStatus, pending, everCheap, Status.cheap] using zero_charge_aux .resident es

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra

/-- A bad physical cut forces a counted debit and at least one repeated
physical token. A debit is funded by a slow source or an earlier entry.
The repeat budget excludes the first token for a direction initially absent. -/
theorem physical_bad_cut_payment (S : Nat) (p : Program) (x : LinVec)
    (nonzero : x ≠ vZero) (n : Nat) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let seen := decide (resident S m x)
    let events := (observeTrace S x p.outputs m p.ops).take n
    badCut seen seen events = true →
      0 < repeats seen events ∧
        (0 < slowCharges (startStatus seen) events ∨
         0 < restoreWrites (startStatus seen) events) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let seen : Bool := decide (resident S m x)
  let events := (observeTrace S x p.outputs m p.ops).take n
  let status := startStatus seen
  change badCut seen seen events = true → 0 < repeats seen events ∧
    (0 < slowCharges status events ∨ 0 < restoreWrites status events)
  intro cut
  have pay : 0 < charges status events := by
    apply Nat.pos_of_ne_zero
    intro zero
    have absent := (zero_charge_iff_no_bad_cut _ _).mp zero
    rw [cut] at absent
    contradiction
  have budget : charges status events + (endStatus status events).credit ≤ repeats seen events :=
    prefix_budget S p x nonzero n
  constructor
  · omega
  · rw [charges_eq_split] at pay
    have reserve := restore_budget status events
    have noCredit (b : Bool) : (startStatus b).credit = 0 := by cases b <;> rfl
    dsimp only [status] at reserve
    simp only [noCredit, Nat.zero_add] at reserve
    change 0 < slowCharges (startStatus seen) events ∨ 0 < restoreWrites (startStatus seen) events
    dsimp only [status] at pay
    omega

end Matmul4x4.Proofs.ReentryEscrow
