import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.LastCopyCharge

open Classical
open Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

/-- Equality is on the whole integer polynomial and allows exact alternate reads. -/
def Cheap (S : Nat) (v : Poly) (m : Mem) : Prop :=
  ∃ a, 0 < a ∧ a ≤ S ∧ memGet m a = some v

def Demand (v : Poly) (m next : Mem) (i : Inst) (tail : List Inst)
    (out : List Nat) : Prop :=
  isMulInst i = true ∧ instDst i ∈ qLiveExactBefore next tail out ∧
    (∃ z, memGet next (instDst i) = some z ∧ qOfPoly z ≠ qZero) ∧
    ∃ a ∈ instSrcs i, memGet m a = some v

/-- A suffix demand is tested at its pre-write instruction boundary. -/
noncomputable def DemandAhead (v : Poly) (out : List Nat) : Mem → List Inst → Prop
  | _, [] => False
  | m, i :: tail =>
    match stepInst m 0 i with
    | none => False
    | some (next, _) => Demand v m next i tail out ∨ DemandAhead v out next tail

/-- A unit of potential at a cut with cheap history and a live future demand. -/
noncomputable def pending (S : Nat) (v : Poly) (seen : Prop) (m : Mem)
    (ops : List Inst) (out : List Nat) : Nat :=
  if seen ∧ ¬Cheap S v m ∧ DemandAhead v out m ops then 1 else 0

/-- Pay on the first exact use while absent or on the first recovering write.
The delay constructor keeps the operand absent and skips no exact demand. -/
inductive Payment (S : Nat) (v : Poly) (out : List Nat) : Mem → List Inst → Prop
  | slow {m next i tail cost}
      (step : stepInst m 0 i = some (next, cost))
      (demand : Demand v m next i tail out)
      (source : ∃ a ∈ instSrcs i, S < a ∧ memGet m a = some v) :
      Payment S v out m (i :: tail)
  | entry {m next i tail cost}
      (step : stepInst m 0 i = some (next, cost))
      (absent : ¬Cheap S v m)
      (destination : 0 < instDst i ∧ instDst i ≤ S ∧ memGet next (instDst i) = some v) :
      Payment S v out m (i :: tail)
  | delay {m next i tail cost}
      (step : stepInst m 0 i = some (next, cost))
      (noDemand : ¬Demand v m next i tail out)
      (absent : ¬Cheap S v next)
      (later : Payment S v out next tail) :
      Payment S v out m (i :: tail)

private theorem successful_write {m next : Mem} {i : Inst} {cost : Nat}
    (step : stepInst m 0 i = some (next, cost)) :
    ∃ z, next = memSet m (instDst i) z := by
  cases i with
  | copy d s =>
    obtain ⟨z, _, rfl⟩ := stepInst_copy_inv step
    exact ⟨z, rfl⟩
  | add d a b | sub d a b =>
    obtain ⟨x, y, _, _, rfl⟩ := by
      first | exact stepInst_add_inv step | exact stepInst_sub_inv step
    exact ⟨_, rfl⟩
  | mul d a b =>
    obtain ⟨x, y, z, _, _, _, rfl⟩ := stepInst_mul_inv step
    exact ⟨z, rfl⟩

private theorem supply {S : Nat} {v : Poly} {m next : Mem}
    {i : Inst} {cost : Nat} (step : stepInst m 0 i = some (next, cost))
    (absent : ¬Cheap S v m) (now : Cheap S v next) :
    0 < instDst i ∧ instDst i ≤ S ∧ memGet next (instDst i) = some v := by
  obtain ⟨a, pos, low, read⟩ := now
  obtain ⟨z, rfl⟩ := successful_write step
  by_cases eq : a = instDst i
  · simpa only [eq] using And.intro pos (And.intro low read)
  · exact False.elim (absent ⟨a, pos, low, by
      simpa only [memGet_memSet_ne _ _ eq] using read⟩)

private theorem pays_of_absent {S : Nat} {v : Poly} {out : List Nat}
    {ops : List Inst} {m : Mem} (absent : ¬Cheap S v m)
    (future : DemandAhead v out m ops) :
    Payment S v out m ops := by
  induction ops generalizing m with
  | nil => exact False.elim future
  | cons i tail ih =>
    cases step : stepInst m 0 i with
    | none => simp [DemandAhead, step] at future
    | some p =>
      obtain ⟨next, cost⟩ := p
      simp only [DemandAhead, step] at future
      by_cases due : Demand v m next i tail out
      · have witness := due
        obtain ⟨_, _, _, a, src, read⟩ := witness
        have pos := ((stepInst_srcs_pos step).2 a src).1
        have high : S < a := by
          exact Nat.lt_of_not_ge (fun low => absent ⟨a, pos, low, read⟩)
        exact .slow step due ⟨a, src, high, read⟩
      · by_cases restored : Cheap S v next
        · exact .entry step absent (supply step absent restored)
        · exact .delay step due restored (ih restored (future.resolve_left due))

/-- A pending loss forces one physical payer in the remaining trace. -/
theorem pending_pays {S : Nat} {v : Poly} {seen : Prop} {m : Mem}
    {ops : List Inst} {out : List Nat} (h : pending S v seen m ops out = 1) :
    Payment S v out m ops := by
  unfold pending at h
  split at h
  · rename_i openLoss
    exact pays_of_absent openLoss.2.1 openLoss.2.2
  · contradiction

/-- The cheap history can be witnessed by the very instruction that
overwrites the last cheap copy. -/
theorem observed_loss_pays {S : Nat} {v : Poly} {before after : Mem}
    {i : Inst} {cost : Nat} {ops : List Inst} {out : List Nat}
    (_step : stepInst before 0 i = some (after, cost))
    (wasCheap : Cheap S v before) (absent : ¬Cheap S v after)
    (future : DemandAhead v out after ops) :
    Payment S v out after ops := by
  apply pending_pays (seen := Cheap S v before)
  simp [pending, wasCheap, absent, future]

/-- An actual COPY re-entry reads from beyond the cheap threshold. -/
theorem copy_entry_reads_slow {S d a cost : Nat} {v : Poly} {m next : Mem}
    (step : stepInst m 0 (.copy d a) = some (next, cost))
    (absent : ¬Cheap S v m) (written : memGet next d = some v) :
    S < a := by
  have pos := ((stepInst_srcs_pos step).2 a (by simp [instSrcs])).1
  obtain ⟨z, read, rfl⟩ := stepInst_copy_inv step
  rw [memGet_memSet_eq] at written
  cases Option.some.inj written
  exact Nat.lt_of_not_ge (fun low => absent ⟨a, pos, low, read⟩)

/-- A nonzero linear operand cannot re-enter as the result of a MUL. -/
theorem linear_entry_ne_mul {i : Inst} {v : Poly} {m next : Mem} {cost : Nat}
    (linear : lOfPoly v ≠ vZero)
    (valid : ∀ a q, memGet m a = some q → ValidDeg q)
    (step : stepInst m 0 i = some (next, cost))
    (written : memGet next (instDst i) = some v) :
    isMulInst i = false := by
  cases i with
  | copy | add | sub => rfl
  | mul d a b =>
    obtain ⟨x, y, z, left, right, mul, rfl⟩ := stepInst_mul_inv step
    simp only [instDst, memGet_memSet_eq] at written
    cases Option.some.inj written
    exact False.elim (linear (polyMulChecked_props (valid _ _ left) (valid _ _ right) mul).2.1)

/-- An equal cheap alias can replace either product source while preserving
the entire post-instruction memory. The cost uses the new source tier. -/
theorem reroute_mul {m : Mem} {d a b a' b' cost : Nat} {x y z : Poly}
    (dpos : 0 < d) (apos : 0 < a') (bpos : 0 < b')
    (left : memGet m a = some x) (right : memGet m b = some y)
    (leftAlias : memGet m a' = memGet m a) (rightAlias : memGet m b' = memGet m b)
    (mul : polyMulChecked x y = some z) :
    stepInst m cost (.mul d a' b') =
      some (memSet m d z, cost + addrCost a' + addrCost b') := by
  simp [stepInst, Nat.not_lt.mpr dpos, Nat.not_lt.mpr apos, Nat.not_lt.mpr bpos,
    leftAlias, rightAlias, left, right, mul]

/-- A cheap exact alternate read strictly saves cost at the four-cell tier. -/
theorem reroute_four_saves {m : Mem} {d a b a' cost : Nat} {x y z : Poly}
    (dpos : 0 < d) (bpos : 0 < b) (high : 4 < a)
    (apos : 0 < a') (low : a' ≤ 4)
    (left : memGet m a = some x) (right : memGet m b = some y)
    (alias : memGet m a' = some x) (mul : polyMulChecked x y = some z) :
    ∃ cheaper, cheaper < cost + addrCost a + addrCost b ∧
      stepInst m cost (.mul d a' b) = some (memSet m d z, cheaper) := by
  refine ⟨cost + addrCost a' + addrCost b, ?_, ?_⟩
  · have slow := addrCost_gt_of_gt_sq (a := a) (k := 2) (by decide) high
    have cheap : addrCost a' ≤ 2 := by
      have range : a' = 1 ∨ a' = 2 ∨ a' = 3 ∨ a' = 4 := by omega
      rcases range with h | h | h | h <;> rw [h] <;> decide
    omega
  · exact reroute_mul dpos apos bpos left right (alias.trans left.symm) rfl mul

end Matmul4x4.Proofs.LastCopyCharge
