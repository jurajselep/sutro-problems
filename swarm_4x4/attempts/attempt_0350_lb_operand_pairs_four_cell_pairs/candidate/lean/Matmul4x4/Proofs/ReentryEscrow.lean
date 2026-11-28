import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.ReentryEscrow

/-- Read demand precedes the write that determines post-instruction residency.
The token records an actual entry or an actual slow exact source. -/
structure Event where
  cheapAfter : Bool
  demand : Bool
  token : Bool

inductive Status
  | cold
  | resident
  | lost
  | restored
  deriving DecidableEq

def Status.cheap : Status → Bool
  | .resident | .restored => true
  | .cold | .lost => false

/-- A restoring token remains available until the first demand or another loss. -/
def Status.credit : Status → Nat
  | .restored => 1
  | _ => 0

def Status.next (s : Status) (e : Event) : Status :=
  match s with
  | .cold => if e.cheapAfter then .resident else .cold
  | .resident => if e.cheapAfter then .resident else .lost
  | .lost =>
    if e.demand then
      if e.cheapAfter then .resident else .cold
    else if e.cheapAfter then .restored else .lost
  | .restored =>
    if e.cheapAfter then
      if e.demand then .resident else .restored
    else .lost

def Status.charge (s : Status) (e : Event) : Nat :=
  match s with
  | .lost | .restored => e.demand.toNat
  | _ => 0

theorem Status.cheap_next (s : Status) (e : Event) : (s.next e).cheap = e.cheapAfter := by
  rcases e with ⟨after, demand, token⟩
  cases s <;> cases after <;> cases demand <;> rfl

def Ledger : Bool → List Event → Prop
  | _, [] => True
  | cheap, e :: rest =>
    (cheap = false → e.demand = true ∨ e.cheapAfter = true → e.token = true) ∧
      Ledger e.cheapAfter rest

/-- Paying a debit or saving a restoration credit consumes one repeated token.
A credit can cross the cut, and can never be redeemed twice. -/
theorem step_budget (s : Status) (seen : Bool) (e : Event)
    (known : s ≠ .cold → seen = true)
    (supply : s.cheap = false → e.demand = true ∨ e.cheapAfter = true → e.token = true) :
    (s.next e ≠ .cold → (seen || e.token) = true) ∧
      s.charge e + (s.next e).credit ≤ s.credit + (seen && e.token).toNat := by
  rcases e with ⟨after, demand, token⟩
  cases s <;> cases seen <;> cases after <;> cases demand <;> cases token <;>
    simp_all [Status.cheap, Status.next, Status.charge, Status.credit]

def endStatus : Status → List Event → Status
  | s, [] => s
  | s, e :: rest => endStatus (s.next e) rest

def charges : Status → List Event → Nat
  | _, [] => 0
  | s, e :: rest => s.charge e + charges (s.next e) rest

def repeats : Bool → List Event → Nat
  | _, [] => 0
  | seen, e :: rest => (seen && e.token).toNat + repeats (seen || e.token) rest

/-- Local bound for any instruction window. When the last cheap copy is already
missing at its left cut, the window receives zero restoration credit. -/
theorem window_budget (events : List Event) (s : Status) (seen : Bool)
    (known : s ≠ .cold → seen = true) (ledger : Ledger s.cheap events) :
    charges s events + (endStatus s events).credit ≤ s.credit + repeats seen events := by
  induction events generalizing s seen with
  | nil => simp [charges, endStatus, repeats]
  | cons e rest ih =>
    obtain ⟨supply, tail⟩ := ledger
    obtain ⟨known', payment⟩ := step_budget s seen e known supply
    have tail' : Ledger (s.next e).cheap rest := by rwa [Status.cheap_next]
    have suffix := ih (s.next e) (seen || e.token) known' tail'
    simp only [charges, endStatus, repeats]
    omega

private theorem stays_known (s : Status) (e : Event)
    (known : s ≠ .cold) (unpaid : s.charge e = 0) : s.next e ≠ .cold := by
  rcases e with ⟨after, demand, token⟩
  cases s <;> cases after <;> cases demand <;>
    simp_all [Status.next, Status.charge]

private theorem remains_known (es : List Event) (s : Status)
    (known : s ≠ .cold) (unpaid : charges s es = 0) : endStatus s es ≠ .cold := by
  induction es generalizing s with
  | nil => exact known
  | cons e rest ih =>
    simp only [charges, Nat.add_eq_zero_iff] at unpaid
    exact ih _ (stays_known s e known unpaid.1) unpaid.2

private def openLoss : Status → Prop
  | .lost | .restored => True
  | _ => False

private theorem demand_pays (es : List Event) (s : Status)
    (pending : openLoss s) (future : es.any Event.demand = true) :
    0 < charges s es := by
  induction es generalizing s with
  | nil => simp at future
  | cons e rest ih =>
    cases h : e.demand with
    | false =>
      have later : rest.any Event.demand = true := by
        simpa only [List.any_cons, h, Bool.false_or] using future
      have stay : openLoss (s.next e) := by
        cases s <;> cases after : e.cheapAfter <;> simp_all [Status.next, openLoss]
      have unpaid : s.charge e = 0 := by
        cases s <;> simp [Status.charge, h]
      simpa only [charges, unpaid, Nat.zero_add] using ih _ stay later
    | true =>
      have payment : s.charge e = 1 := by
        cases s <;> simp_all [Status.charge, openLoss]
      rw [charges, payment]
      omega

private theorem charges_append (left right : List Event) (s : Status) :
    charges s (left ++ right) = charges s left + charges (endStatus s left) right := by
  induction left generalizing s with
  | nil => simp [charges, endStatus]
  | cons e rest ih => simp [charges, endStatus, ih, Nat.add_assoc]

/-- When a previously resident direction is missing at a cut and an exact
product needs it later, the trace contains a debit. An earlier debit may already
have closed the loss at the cut. -/
theorem demand_after_gap (left right : List Event) (s : Status)
    (present : s.cheap = true) (missing : (endStatus s left).cheap = false)
    (future : right.any Event.demand = true) : 0 < charges s (left ++ right) := by
  rw [charges_append]
  by_cases h : charges s left = 0
  · have known : s ≠ .cold := by
      intro eq
      simp [eq, Status.cheap] at present
    have endKnown := remains_known left s known h
    have pending : openLoss (endStatus s left) := by
      cases eq : endStatus s left <;> simp_all [Status.cheap, openLoss]
    simpa [h] using demand_pays right _ pending future
  · omega

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.TierDecomp

private def valueAt (m : Mem) (a : Nat) (x : LinVec) : Prop :=
  ∃ v, memGet m a = some v ∧ isQZero v ∧ lOfPoly v = x

/-- Residency is by direction, so aliases in different cheap cells matter. -/
def resident (S : Nat) (m : Mem) (x : LinVec) : Prop :=
  x ≠ vZero ∧ ∃ a, 0 < a ∧ a ≤ S ∧ valueAt m a x

private def liveProduct (i : Inst) (next : Mem) (rest : List Inst) (out : List Nat) : Prop :=
  isMulInst i = true ∧ instDst i ∈ qLiveExactBefore next rest out ∧
    ∃ z, memGet next (instDst i) = some z ∧ qOfPoly z ≠ qZero

private def suppliesEntry (S : Nat) (m next : Mem) (i : Inst) (x : LinVec) : Prop :=
  0 < instDst i ∧ instDst i ≤ S ∧ valueAt next (instDst i) x ∧
    match i with
    | .copy _ a => S < a ∧ valueAt m a x
    | .add .. | .sub .. => True
    | .mul .. => False

/-- Only actual slow exact source ports and actual ADD/SUB or slow COPY entries
supply tokens. Both sources are evaluated in the pre-write memory. -/
noncomputable def observe (S : Nat) (m next : Mem) (i : Inst)
    (rest : List Inst) (out : List Nat) (x : LinVec) : Event where
  cheapAfter := decide (resident S next x)
  demand := decide (liveProduct i next rest out ∧
    ∃ a ∈ instSrcs i, valueAt m a x)
  token := decide (suppliesEntry S m next i x ∨
    (liveProduct i next rest out ∧ ∃ a ∈ instSrcs i, S < a ∧ valueAt m a x))

private theorem write_is_entry {S d : Nat} {m : Mem} {v : Poly} {x : LinVec}
    (absent : ¬resident S m x) (present : resident S (memSet m d v) x) :
    0 < d ∧ d ≤ S ∧ isQZero v ∧ lOfPoly v = x := by
  obtain ⟨nonzero, a, pos, low, w, read, qzero, lin⟩ := present
  by_cases alias : a = d
  · subst a
    rw [memGet_memSet_eq] at read
    cases Option.some.inj read
    exact ⟨pos, low, qzero, lin⟩
  · exact False.elim (absent ⟨nonzero, a, pos, low, w,
      by simpa only [memGet_memSet_ne _ _ alias] using read, qzero, lin⟩)

private theorem entry_supplied {S cost : Nat} {m next : Mem} {i : Inst} {x : LinVec}
    (valid : ∀ a v, memGet m a = some v → ValidDeg v)
    (step : stepInst m 0 i = some (next, cost))
    (absent : ¬resident S m x) (present : resident S next x) :
    suppliesEntry S m next i x := by
  have sources := (stepInst_srcs_pos step).2
  cases i with
  | copy d a =>
    obtain ⟨v, read, rfl⟩ := stepInst_copy_inv step
    obtain ⟨pos, low, qzero, lin⟩ := write_is_entry absent present
    have high : S < a := by
      by_cases low : a ≤ S
      · exact False.elim (absent ⟨present.1, a, (sources a (by simp [instSrcs])).1,
          low, v, read, qzero, lin⟩)
      · omega
    exact ⟨pos, low, ⟨v, memGet_memSet_eq _ _ _, qzero, lin⟩, high, v, read, qzero, lin⟩
  | add d a b | sub d a b =>
    obtain ⟨v, w, readV, readW, rfl⟩ := by first | exact stepInst_add_inv step | exact stepInst_sub_inv step
    obtain ⟨pos, low, qzero, lin⟩ := write_is_entry absent present
    exact ⟨pos, low, ⟨_, memGet_memSet_eq _ _ _, qzero, lin⟩, trivial⟩
  | mul d a b =>
    obtain ⟨v, w, z, readV, readW, mul, rfl⟩ := stepInst_mul_inv step
    have hz := (polyMulChecked_props (valid _ _ readV) (valid _ _ readW) mul).2.1
    exact False.elim (present.1 ((write_is_entry absent present).2.2.2.symm.trans hz))

theorem observed_token {S cost : Nat} {m next : Mem} {i : Inst}
    {rest : List Inst} {out : List Nat} {x : LinVec}
    (nonzero : x ≠ vZero) (valid : ∀ a v, memGet m a = some v → ValidDeg v)
    (step : stepInst m 0 i = some (next, cost))
    (absent : ¬resident S m x)
    (event : (observe S m next i rest out x).cheapAfter = true ∨
      (observe S m next i rest out x).demand = true) :
    (observe S m next i rest out x).token = true := by
  simp only [observe, decide_eq_true_eq] at event ⊢
  rcases event with present | ⟨exactMul, a, hsrc, hv⟩
  · exact Or.inl (entry_supplied valid step absent present)
  · have high : S < a := by
      by_cases low : a ≤ S
      · exact False.elim (absent ⟨nonzero, a, ((stepInst_srcs_pos step).2 a hsrc).1,
          low, hv⟩)
      · omega
    exact Or.inr ⟨exactMul, a, hsrc, high, hv⟩

/-- Direction chronology extracted from the physical trace, including the
backwards-exact liveness test for each product. -/
noncomputable def observeTrace (S : Nat) (x : LinVec) (out : List Nat) :
    Mem → List Inst → List Event
  | _, [] => []
  | m, i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) => observe S m next i rest out x :: observeTrace S x out next rest

theorem trace_ledger (S : Nat) (x : LinVec) (out : List Nat) (ops : List Inst)
    (m : Mem) (nonzero : x ≠ vZero)
    (valid : ∀ a v, memGet m a = some v → ValidDeg v) :
    Ledger (decide (resident S m x)) (observeTrace S x out m ops) := by
  induction ops generalizing m with
  | nil => trivial
  | cons i rest ih =>
    cases h : stepInst m 0 i with
    | none => simp [observeTrace, h, Ledger]
    | some pair =>
      obtain ⟨next, cost⟩ := pair
      simp only [observeTrace, h, Ledger]
      constructor
      · intro absent event
        exact observed_token nonzero valid h (by simpa only [decide_eq_false_iff_not] using absent) event.symm
      · exact ih next (stepInst_preserves_validDeg valid h)


def startStatus (resident : Bool) : Status :=
  if resident then .resident else .cold

/-- Every prefix of a physical trace pays its demanded losses and keeps
one token in reserve if its most recent restoration is still awaiting demand. -/
theorem prefix_budget (S : Nat) (p : Program) (x : LinVec) (nonzero : x ≠ vZero)
    (n : Nat) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let seen := decide (resident S m x)
    let s := startStatus seen
    let events := (observeTrace S x p.outputs m p.ops).take n
    charges s events + (endStatus s events).credit ≤ repeats seen events := by
  dsimp
  have start (b : Bool) : (startStatus b).cheap = b := by
    cases b <;> rfl
  have noCredit (b : Bool) : (startStatus b).credit = 0 := by
    cases b <;> rfl
  have known (b : Bool) : startStatus b ≠ .cold → b = true := by
    cases b <;> simp [startStatus]
  have takeLedger (es : List Event) (cheap : Bool) (count : Nat) (h : Ledger cheap es) :
      Ledger cheap (es.take count) := by
    induction es generalizing cheap count with
    | nil => simp [Ledger]
    | cons e rest ih =>
      cases count with
      | zero => simp [Ledger]
      | succ k => exact ⟨h.1, ih _ _ h.2⟩
  have ledger := trace_ledger S x p.outputs p.ops _ nonzero
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
  have budget := window_budget _ _ _ (known _)
    (by rw [start]; exact takeLedger _ _ n ledger)
  simpa only [noCredit, Nat.zero_add] using budget

end Matmul4x4.Proofs.ReentryEscrow
