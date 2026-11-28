/-- A partition into windows whose cut is crossed by a list of distinct
operand directions. Each window contributes its excess over (S). -/
inductive OperandWindows (S : Nat) : List Mem → Mem → Nat → List Inst → Nat → Prop
  | done (past : List Mem) (m : Mem) (c : Nat) (rest : List Inst) :
      OperandWindows S past m c rest 0
  | more {past : List Mem} {m cut exit : Mem} {c cc ec : Nat}
      {before after rest : List Inst} {xs : List LinVec} {deficit : Nat}
      (hbefore : runOps m c before = some (cut,cc))
      (hafter : runOps cut cc after = some (exit,ec))
      (distinct : xs.Nodup)
      (crossing : ∀ x ∈ xs,
        (∃ b ∈ operandBoundaries m before, OperandAvailable S b x) ∧
        (∃ b ∈ operandBoundaries cut after, OperandAvailable S b x))
      (next : OperandWindows S
        (operandHistory (operandHistory past m before) cut after) exit ec rest deficit) :
      OperandWindows S past m c (before ++ (after ++ rest)) ((xs.length - S) + deficit)

/-- The two return charges from disjoint windows cannot use the same
instruction. The same direction may help witness both charges. -/
theorem OperandWindows.le_returns {S : Nat} {past : List Mem} {m : Mem} {c : Nat}
    {ops : List Inst} {deficit : Nat} (h : OperandWindows S past m c ops deficit) :
    deficit ≤ operandReturns S past m ops := by
  induction h with
  | done => exact Nat.zero_le _
  | @more past m cut exit c cc ec before after rest xs deficit hbefore hafter hnd hx _ ih =>
    rw [operandReturns_append S past before _ hbefore,
      operandReturns_append S (operandHistory past m before) after rest hafter]
    have hhist := (operandHistory_contains past before hbefore).2
    have hcut := overlap_le_returns S (operandHistory past m before) cut after xs hnd (by
      intro x hmem
      obtain ⟨⟨b,hb,hba⟩,hf⟩ := hx x hmem
      refine ⟨⟨b,List.mem_cons.mpr (hhist b hb),hba⟩,hf⟩)
    omega

