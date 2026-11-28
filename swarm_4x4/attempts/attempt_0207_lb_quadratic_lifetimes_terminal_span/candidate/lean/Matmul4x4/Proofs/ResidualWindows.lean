import Matmul4x4.Proofs.ResidualRanks

namespace Matmul4x4.Proofs.ResidualWindows

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.ResidualRanks
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

/-- Outputs in a given alternating-rank class, using residuals at the start
of this window and replaying up to the end of the window. -/
noncomputable def rankGroup (m : Mem) (ops : List Inst) (outs : List Nat)
    (rank : Nat) : List Nat := by
  classical
  exact outs.filter fun a => decide (a ∈ ops.map instDst ∧
    ImDimLe (residual ops (memQuad m) a) rank ∧
    (rank = 0 ∨ ¬ ImDimLe (residual ops (memQuad m) a) (rank - 1)))

private theorem rankGroup_written {m : Mem} {ops : List Inst} {outs : List Nat}
    {rank a : Nat} (h : a ∈ rankGroup m ops outs rank) : a ∈ ops.map instDst := by
  classical
  exact (of_decide_eq_true (List.mem_filter.mp h).2).1

/-- A certificate for one tier of one rank class. The projection kills the
opposite tier. The rank demand is for the common contraction space, so
different outputs may share a read. -/
structure Demand (m : Mem) (ops : List Inst) (outs : List Nat)
    (select : Nat → Bool) (minReads : Nat) where
  rank : Nat
  project : QuadForm → QuadForm
  zero : project qZero = qZero
  add : ∀ a b, project (qAdd a b) = qAdd (project a) (project b)
  capacity : Nat
  free : ∀ p ∈ carryOperandReads m [] ops, select p.1 = false → project p.2 = qZero
  paid : ∀ p ∈ carryOperandReads m [] ops, select p.1 = true → ImDimLe (project p.2) capacity
  demand : ∀ n < minReads, ¬ JointImDimLe
    ((rankGroup m ops outs rank).map fun a => project (residual ops (memQuad m) a))
    (capacity * n)

theorem Demand.le_carry_reads {m f : Mem} {c cf : Nat} {ops : List Inst} {outs : List Nat}
    {select : Nat → Bool} {minReads : Nat}
    (hr : runOps m c ops = some (f, cf)) (cert : Demand m ops outs select minReads) :
    minReads ≤ ((carryOperandReads m [] ops).filter fun p => select p.1).length := by
  apply Nat.le_of_not_gt
  intro h
  exact cert.demand _ h
    (residual_carry_tier_rank ops hr _ (fun _ ha => rankGroup_written ha)
      select cert.project cert.zero cert.add cert.capacity cert.free cert.paid)

theorem Demand.le_reads {m f : Mem} {c cf : Nat} {ops : List Inst} {outs : List Nat}
    {select : Nat → Bool} {minReads : Nat}
    (hr : runOps m c ops = some (f, cf)) (cert : Demand m ops outs select minReads) :
    minReads ≤ ((operandReads m ops).filter fun p => select p.1).length :=
  Nat.le_trans (cert.le_carry_reads hr) (((carry_reads_sublist ops m []).filter _).length_le)

theorem operandReads_append (ops next : List Inst) {m mid : Mem} {c cm : Nat}
    (h : runOps m c ops = some (mid, cm)) :
    operandReads m (ops ++ next) = operandReads m ops ++ operandReads mid next := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1, operandReads]
  | cons i tail ih =>
    simp only [runOps] at h
    cases hs : stepInst m c i with
    | none => simp [hs] at h
    | some res =>
      obtain ⟨m', c'⟩ := res
      rw [hs] at h
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, operandReads, hs0, ih h, List.append_assoc]

/-- Distinct windows can charge the same carried version again, since the
two demand certificates count disjoint physical read occurrences. The two
tiers can use different rank classes and different projections. -/
theorem two_window_reads {front suffix : List Inst} {m mid f : Mem}
    {c cm cf s cheap₁ cheap₂ expensive₁ expensive₂ : Nat} {outs₁ outs₂ : List Nat}
    (h₁ : runOps m c front = some (mid, cm))
    (h₂ : runOps mid cm suffix = some (f, cf))
    (hc₁ : Demand m front outs₁ (fun a => decide (a ≤ s)) cheap₁)
    (hc₂ : Demand mid suffix outs₂ (fun a => decide (a ≤ s)) cheap₂)
    (he₁ : Demand m front outs₁ (fun a => decide (s < a)) expensive₁)
    (he₂ : Demand mid suffix outs₂ (fun a => decide (s < a)) expensive₂) :
    cheap₁ + cheap₂ ≤ ((operandReads m (front ++ suffix)).filter
      fun p => decide (p.1 ≤ s)).length ∧
    expensive₁ + expensive₂ ≤ traceCount isQNonZero s m (front ++ suffix) := by
  have hc := Nat.add_le_add (hc₁.le_reads h₁) (hc₂.le_reads h₂)
  have he := Nat.add_le_add (he₁.le_reads h₁) (he₂.le_reads h₂)
  rw [← expensive_read_count, operandReads_append front suffix h₁]
  simpa only [List.filter_append, List.length_append] using And.intro hc he


/-- For a rank-`r` class containing a true output, both tier-specific carry
floors and the terminal derived reads can be charged before reserving
the fresh reads needed by that class. -/
theorem carry_and_fresh_budget {ops : List Inst} {m f : Mem} {c cf s cheap expensive r a : Nat}
    {outs : List Nat}
    (run : runOps m c ops = some (f, cf))
    (valid : ∀ b v, memGet m b = some v → ValidDeg v)
    (member : a ∈ rankGroup m ops outs r)
    (final_rank : ¬ ImDimLe (memQuad f a) 7)
    (hc : Demand m ops outs (fun b => decide (b ≤ s)) cheap)
    (he : Demand m ops outs (fun b => decide (s < b)) expensive) :
    8 - r ≤ 2 * ((operandReads m ops).length - (cheap + expensive +
      (terminalDerivedReads outs m [] (fun _ => false) ops).length)) := by
  classical
  let carried := carryOperandReads m [] ops
  let fresh := freshReads m (fun _ => false) ops
  let terminal := terminalDerivedReads outs m [] (fun _ => false) ops
  let low : (Nat × QuadForm) → Bool := fun p => decide (p.1 ≤ s)
  let high : (Nat × QuadForm) → Bool := fun p => decide (s < p.1)
  have tiers (reads : List (Nat × QuadForm)) :
      reads.length = (reads.filter low).length + (reads.filter high).length := by
    apply filter_partition_length
    intro p _
    by_cases h : p.1 ≤ s
    · simp [low, high, h, show ¬ s < p.1 by omega]
    · simp [low, high, h, show s < p.1 by omega]
  have carry_le {select : Nat → Bool} {n : Nat} (cert : Demand m ops outs select n) :
      n ≤ (carried.filter fun p => select p.1).length := by
    exact cert.le_carry_reads run
  have hl := carry_fresh_terminal_le outs ops m [] (fun _ => false)
    (fun b => decide (b ≤ s)) (by simp)
  have hh := carry_fresh_terminal_le outs ops m [] (fun _ => false)
    (fun b => decide (s < b)) (by simp)
  change (carried.filter low).length + (fresh.filter low).length + (terminal.filter low).length ≤
    ((operandReads m ops).filter low).length at hl
  change (carried.filter high).length + (fresh.filter high).length + (terminal.filter high).length ≤
    ((operandReads m ops).filter high).length at hh
  have hcs := carry_le hc
  have hes := carry_le he
  change cheap ≤ (carried.filter low).length at hcs
  change expensive ≤ (carried.filter high).length at hes
  have hbudget := tiers (operandReads m ops)
  have hfresh := tiers fresh
  have hterminal := tiers terminal
  have hrank : ImDimLe (residual ops (memQuad m) a) r :=
    (of_decide_eq_true (List.mem_filter.mp member).2).2.1
  have need := fresh_reads_of_output_rank ops run valid final_rank hrank
  change 8 - r ≤ 2 * fresh.length at need
  change 8 - r ≤ 2 * ((operandReads m ops).length - (cheap + expensive + terminal.length))
  omega

end Matmul4x4.Proofs.ResidualWindows
