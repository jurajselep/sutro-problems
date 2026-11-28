import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.ReentryPotential

/-- One step of the chronology of a fixed operand direction. Demand is
measured before the write, and cheap residency is measured after it. -/
structure Event where
  cheapAfter : Bool
  exactDemand : Bool
  token : Bool

/-- The tier ledger supplies a token at an actual entry, or an exact
source read while the operand has no cheap copy. -/
def ValidLedger : Bool → List Event → Prop
  | _, [] => True
  | cheap, event :: rest =>
    ((cheap = false → event.cheapAfter = true ∨ event.exactDemand = true →
      event.token = true)) ∧ ValidLedger event.cheapAfter rest

private def demandBeforeLoss : List Event → Bool
  | [] => false
  | event :: rest => event.exactDemand || (event.cheapAfter && demandBeforeLoss rest)

private def discharge (cheap pending : Bool) (event : Event) (rest : List Event) : Bool :=
  !cheap && pending &&
    (event.exactDemand || (event.cheapAfter && demandBeforeLoss rest))

private def nextPending (cheap pending : Bool) (event : Event) : Bool :=
  !event.cheapAfter && (cheap || (pending && !event.exactDemand))

/-- Debit at the first demanded expensive use, or at the first restoring
write if an exact product needs the restored direction before its next loss. -/
def charges : Bool → Bool → List Event → Nat
  | _, _, [] => 0
  | cheap, pending, event :: rest =>
    (discharge cheap pending event rest).toNat +
      charges event.cheapAfter (nextPending cheap pending event) rest

/-- Redundancy of the tokens alone, independent of the residency history. -/
def repeats : Bool → List Event → Nat
  | _, [] => 0
  | seen, event :: rest =>
    (seen && event.token).toNat + repeats (seen || event.token) rest

/-- The scan remains valid when started at an internal cut, with the known
token and pending-loss state passed across the cut. -/
theorem charges_le_repeats (events : List Event) (cheap pending seen : Bool)
    (ledger : ValidLedger cheap events)
    (known : cheap = true ∨ pending = true → seen = true) :
    charges cheap pending events ≤ repeats seen events := by
  induction events generalizing cheap pending seen with
  | nil => simp [charges, repeats]
  | cons event rest ih =>
    obtain ⟨head, tail⟩ := ledger
    have hpay : discharge cheap pending event rest = true →
        (seen && event.token) = true := by
      simp only [discharge, Bool.and_eq_true, Bool.or_eq_true]
      rintro ⟨⟨absent, openLoss⟩, demand | ⟨entry, _⟩⟩
      · exact ⟨known (Or.inr openLoss), head (by cases cheap <;> simp_all) (Or.inr demand)⟩
      · exact ⟨known (Or.inr openLoss), head (by cases cheap <;> simp_all) (Or.inl entry)⟩
    have hnext : event.cheapAfter = true ∨ nextPending cheap pending event = true →
        (seen || event.token) = true := by
      intro state
      rw [Bool.or_eq_true]
      rcases state with entry | pending'
      · cases e : cheap
        · exact Or.inr (head e (Or.inl entry))
        · exact Or.inl (known (Or.inl e))
      · simp only [nextPending, Bool.and_eq_true, Bool.or_eq_true] at pending'
        rcases pending'.2 with present | ⟨openLoss, _⟩
        · exact Or.inl (known (Or.inl present))
        · exact Or.inl (known (Or.inr openLoss))
    have hcharge : (discharge cheap pending event rest).toNat ≤ (seen && event.token).toNat := by
      cases h : discharge cheap pending event rest
      · simp
      · simp [hpay h]
    exact Nat.add_le_add hcharge (ih _ _ _ tail hnext)

/-- An initially cheap direction has already received its initial slot token. -/
theorem initial_budget (events : List Event) (cheap : Bool) (ledger : ValidLedger cheap events) :
    charges cheap false events ≤ repeats cheap events := by
  apply charges_le_repeats _ _ _ _ ledger
  simp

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
  exactDemand := decide (liveProduct i next rest out ∧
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
      (observe S m next i rest out x).exactDemand = true) :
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
    ValidLedger (decide (resident S m x)) (observeTrace S x out m ops) := by
  induction ops generalizing m with
  | nil => trivial
  | cons i rest ih =>
    cases h : stepInst m 0 i with
    | none => simp [observeTrace, h, ValidLedger]
    | some pair =>
      obtain ⟨next, cost⟩ := pair
      simp only [observeTrace, h, ValidLedger]
      constructor
      · intro absent event
        exact observed_token nonzero valid h (by simpa only [decide_eq_false_iff_not] using absent) event
      · exact ih next (stepInst_preserves_validDeg valid h)

/-- Each charged physical loss spends a repeated direction token at its own
tier. Initial residency supplies the first token for that direction. -/
theorem program_budget (S : Nat) (p : Program) (x : LinVec) (nonzero : x ≠ vZero) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let start := decide (resident S m x)
    let events := observeTrace S x p.outputs m p.ops
    charges start false events ≤ repeats start events := by
  apply initial_budget
  apply trace_ledger _ _ _ _ _ nonzero
  intro a v hv
  exact (initMem_validDeg_and_qZero p.inputs a v hv).1

open Matmul4x4.Proofs.Pigeonhole

/-- The directionwise bounds sum over any finite catalogue of nonzero directions.
A catalogue of distinct directions assigns each recorded port to its own direction. -/
theorem catalogue_budget (S : Nat) (p : Program) (xs : List LinVec)
    (nonzero : ∀ x ∈ xs, x ≠ vZero) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let start := fun x => decide (resident S m x)
    let events := fun x => observeTrace S x p.outputs m p.ops
    sumList (fun x => charges (start x) false (events x)) xs ≤
      sumList (fun x => repeats (start x) (events x)) xs := by
  exact sumList_le _ _ _ (fun x hx => program_budget S p x (nonzero x hx))

private theorem count_support {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = sumList (fun x => b2n (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih, Nat.add_comm]

private theorem sum_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumList (fun x => sumList (f x) ys) xs =
      sumList (fun y => sumList (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons, sumList_add, ih]

/-- Count an input coordinate at most once per exact product, even when
both endpoints carry it. The four-use bound applies regardless of retiming. -/
theorem coordinate_budget (ws : List (LinVec × LinVec))
    (span : ∀ i j : Fin 4,
      InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    128 ≤ sumList (fun w => sumList (fun u => b2n (hasU u w)) (List.finRange 32)) ws := by
  have h := sumList_le (fun _ => 4) (fun u => (ws.filter (hasU u)).length)
    (List.finRange 32) (fun u _ => wedges_filter_hasU_ge_4 u ws span)
  simp only [sumList_const, List.length_finRange] at h
  simp only [count_support] at h
  rwa [sum_exchange] at h

theorem exact_coordinate_budget (p : Program) {f : Mem} {cost : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f, cost))
    (hc : collectOutputs f cost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    128 ≤ sumList (fun w => sumList (fun u => b2n (hasU u w)) (List.finRange 32))
      (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs) :=
  coordinate_budget _ (ExactProducts.spans_outputs p hr hc)

end Matmul4x4.Proofs.ReentryPotential
