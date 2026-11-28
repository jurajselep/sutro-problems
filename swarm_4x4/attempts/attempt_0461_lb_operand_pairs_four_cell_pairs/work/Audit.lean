import Matmul4x4.Proofs.IsotropicRestriction

open Matmul4x4.Proofs Algebra Pigeonhole IsotropicRestriction

private def columns (i : Fin 32) : List (Fin 32) :=
  if i = 6 then [] else [i]

private def retained : QuadForm := wedge (unitVec 6) (unitVec 7)

private def target : QuadForm :=
  qAdd (wedge (unitVec 0) (unitVec 1))
    (qAdd (wedge (unitVec 2) (unitVec 3)) (wedge (unitVec 4) (unitVec 5)))

private theorem retained_vanishes : pull columns retained = qZero := by
  apply pull_wedge_zero
  left
  funext i
  by_cases hi : i = 6
  · simp [pullLinear, columns, hi, evaluate, vZero]
  · have hb : (i == (6 : Fin 32)) = false := beq_false_of_ne hi
    simp [pullLinear, columns, hi, evaluate, unitVec, vZero, hb, bxor_false]

private def pivots : List LinVec :=
  List.ofFn (fun i : Fin 6 => iota (pull columns target) ⟨i.val, by omega⟩)

private def pivotColumn (j : Nat) : Fin 32 := ⟨(j ^^^ 1) % 32, Nat.mod_lt _ (by decide)⟩

private def evalPivot (j : Nat) (v : LinVec) : Bool := v (pivotColumn j)

private theorem finitePivots : ∀ i j : Fin 6,
    evalPivot j.val (nthDef vZero pivots i.val) = (i.val == j.val) := by decide

theorem synthetic_needs_three (other : List (LinVec × LinVec))
    (hspan : InSpan quadXorMod (([(unitVec 6, unitVec 7)] ++ other).map (fun w => wedge w.1 w.2)) target) :
    3 ≤ other.length := by
  obtain ⟨gs, hlen, hs⟩ := budget columns [(unitVec 6, unitVec 7)] other target
    (by intro w hw; simp only [List.mem_singleton] at hw; rw [hw]; exact retained_vanishes) hspan
  have hpLen : pivots.length = 6 := by simp [pivots]
  have hp : pivots.length ≤ gs.length := by
    apply pivots_le_length linXorMod gs pivots evalPivot (fun _ => rfl) (fun _ _ _ => rfl)
    · intro i j hi hj
      rw [hpLen] at hi hj
      exact finitePivots ⟨i, hi⟩ ⟨j, hj⟩
    · intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact hs ⟨i.val, by omega⟩
  omega

#print axioms Matmul4x4.Proofs.IsotropicRestriction.pull_wedge
#print axioms Matmul4x4.Proofs.IsotropicRestriction.program_budget
#print axioms synthetic_needs_three
