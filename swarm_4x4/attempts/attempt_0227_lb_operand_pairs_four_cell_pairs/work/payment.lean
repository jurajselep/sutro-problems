/-- A direction is present if some positive cheap cell has the same nonzero
linear projection and zero alternating quadratic projection. -/
def cheapPresent (S : Nat) (m : Mem) (x : LinVec) : Prop :=
  x ≠ vZero ∧ ∃ a v, 0 < a ∧ a ≤ S ∧ memGet m a = some v ∧ isQZero v ∧ lOfPoly v = x

private def required (m : Mem) (ops : List Inst) (out : List Nat) (x : LinVec) : Prop :=
  ∃ w ∈ collectEssMulWedgesExact m ops out, w.1 = x ∨ w.2 = x

/-- One occurrence per direction per instruction can discharge a pending loss. -/
private noncomputable def keepBatch (pay : LinVec → Prop) : List LinVec → List LinVec
  | [] => []
  | x :: xs =>
    if pay x then keepBatch (fun y => pay y ∧ y ≠ x) xs
    else x :: keepBatch pay xs

private theorem keepBatch_le (pay : LinVec → Prop) (xs : List LinVec) :
    (keepBatch pay xs).length ≤ xs.length := by
  induction xs generalizing pay with
  | nil => simp [keepBatch]
  | cons x xs ih =>
    by_cases h : pay x <;> simp [keepBatch, h]
    · exact Nat.le_trans (ih _) (Nat.le_succ _)
    · exact ih _

private theorem keepBatch_covers (past : List LinVec) (pay : LinVec → Prop)
    (xs : List LinVec) (hp : ∀ x, pay x → x ∈ past) :
    ∀ x ∈ xs, x ∈ past ∨ x ∈ keepBatch pay xs := by
  induction xs generalizing pay with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases h : pay x
      · exact Or.inl (hp _ h)
      · exact Or.inr (by simp [keepBatch, h])
    · by_cases h : pay a
      · simpa [keepBatch, h] using ih (fun y => pay y ∧ y ≠ a) (fun y hy => hp y hy.1) x hx
      · rcases ih pay hp x hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (by simp [keepBatch, h, hx])

/-- For an open loss, a payment is either a recorded exact source read while
absent or a recorded restoring write with a later exact demand. -/
private def payment (S : Nat) (out : List Nat) (rest : List Inst) (m next : Mem)
    (i : Inst) (past : List LinVec) (pending : LinVec → Prop) (x : LinVec) : Prop :=
  x ∈ past ∧ pending x ∧ ¬ cheapPresent S m x ∧
    ((isMulInst i = true) ∨ (cheapPresent S next x ∧ required next rest out x))

private noncomputable def retained (S : Nat) (out : List Nat) :
    Mem → List Inst → List LinVec → (LinVec → Prop) → List LinVec
  | _, [], past, _ => past
  | m, i :: rest, past, pending =>
    match stepInst m 0 i with
    | none => past
    | some (next, _) =>
      let tokens := stepTokens S out rest m next i
      let pay := payment S out rest m next i past pending
      let keep := keepBatch pay tokens
      let pending' := fun x =>
        (cheapPresent S m x ∧ ¬cheapPresent S next x) ∨
          (pending x ∧ ¬cheapPresent S next x ∧ ¬(x ∈ tokens ∧ pay x))
      retained S out next rest (past ++ keep) pending'

private theorem retained_budget (S : Nat) (out : List Nat) (ops : List Inst) :
    ∀ m past pending, let result := retained S out m ops past pending
      let ledger := past ++ hallTokens S out m ops
      result.length ≤ ledger.length ∧ ledger ⊆ result := by
  induction ops with
  | nil => simp [retained, hallTokens]
  | cons i rest ih =>
    intro m past pending
    cases h : stepInst m 0 i with
    | none => simp [retained, hallTokens, h]
    | some mc =>
      rcases mc with ⟨next, cost⟩
      let tokens := stepTokens S out rest m next i
      let pay := payment S out rest m next i past pending
      let keep := keepBatch pay tokens
      let pending' := fun x =>
        (cheapPresent S m x ∧ ¬cheapPresent S next x) ∨
          (pending x ∧ ¬cheapPresent S next x ∧ ¬(x ∈ tokens ∧ pay x))
      have aux := ih next (past ++ keep) pending'
      dsimp only at aux
      simp only [retained, hallTokens, h]
      change (retained S out next rest (past ++ keep) pending').length ≤
          (past ++ (tokens ++ hallTokens S out next rest)).length ∧
        past ++ (tokens ++ hallTokens S out next rest) ⊆ retained S out next rest (past ++ keep) pending'
      constructor
      · have hlen := keepBatch_le pay tokens
        simp only [List.length_append] at aux ⊢
        omega
      · intro x hx
        apply aux.2
        simp only [List.mem_append] at hx ⊢
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl hx)
        · rcases keepBatch_covers past pay tokens (fun _ h => h.1) x hx with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr hx)
        · exact Or.inr hx

private noncomputable def retainedLedger (S : Nat) (p : Program) : List LinVec :=
  retained S p.outputs (initialMemory p) p.ops
    (initialHallTokens S (initialMemory p)).reverse (fun _ => False)

/-- The potential debits the first recorded payment for each last-copy loss
that is followed by an exact product demand. -/
noncomputable def lossCharges (S : Nat) (p : Program) : Nat :=
  (hallTokenLedger S p).length - (retainedLedger S p).length

private theorem uniqueDirections_nodup (xs : List LinVec) : (uniqueDirections xs).Nodup := by
  induction xs with
  | nil => simp [uniqueDirections]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa [uniqueDirections, h] using ih
    · simpa [uniqueDirections, h, List.nodup_cons, mem_uniqueDirections] using ih

/-- Each discharged last-copy obligation consumes a redundant Hall entry. -/
theorem lossCharges_le_reuses (S : Nat) (p : Program) :
    lossCharges S p ≤ hallTokenReuses S p := by
  have h := retained_budget S p.outputs p.ops (initialMemory p)
    (initialHallTokens S (initialMemory p)).reverse (fun _ => False)
  have hsub : uniqueDirections (hallTokenLedger S p) ⊆ retainedLedger S p :=
    fun _ hx => h.2 ((mem_uniqueDirections _ _).mp hx)
  have hlen := List.Nodup.length_le_of_subset (uniqueDirections_nodup _) hsub
  unfold lossCharges hallTokenReuses
  omega

/-- A single cover pays for the operand directions, ADD/SUB source ports,
and the charged last-copy losses. -/
theorem hall_cover_loss (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (initialMemory p) 0 p.ops = some (f,cf)) :
    let m := initialMemory p
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops + 2 * lossCharges S p ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  obtain ⟨cc, hmem, hcost⟩ := hall_cover_reuses S p hr
  have h := lossCharges_le_reuses S p
  exact ⟨cc, hmem, by omega⟩

