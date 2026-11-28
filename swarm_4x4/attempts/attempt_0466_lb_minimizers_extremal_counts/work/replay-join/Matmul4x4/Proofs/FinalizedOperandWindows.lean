import Matmul4x4.Proofs.OrderedResidency
import Matmul4x4.Proofs.OperandWindows

namespace Matmul4x4.Proofs.FinalizedOperandWindows
open Matmul4x4.Spec Algebra Pigeonhole SpaceTime TierDecomp LoomisWhitney
open OrderedResidency OperandWindows

private theorem output_linear_table :
    (finList 16).all (fun i =>
      (finList 32).all (fun j =>
        !lOfPoly (nthDef [] (expectedMatmulOutputs 4) i.val) j)) = true := by
  decide

private theorem output_linear (i : Fin 16) :
    lOfPoly (nthDef [] (expectedMatmulOutputs 4) i.val) = vZero := by
  funext j
  have bit := forall_fin_of_all _ (forall_fin_of_all _ output_linear_table i) j
  simpa [vZero] using bit

/-- A final address is permanent at the cut if the rest of the trace
will not overwrite it. -/
def sealed (outs : List Nat) (rest : List Inst) (a : Nat) : Bool :=
  decide (a ∈ outs ∧ a ∉ rest.map instDst)

/-- The ordered ranks and the linear window budget refer to the same cut.
Every permanent output removes one cheap starting generator. -/
theorem window_after_final_outputs (p : Program) (hv : ValidMatmul4x4 p)
    {pre window tail : List Inst} (split : p.ops = pre ++ (window ++ tail))
    (S : Nat) :
    ∃ m c,
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m, c) ∧
      (∀ a, sealed p.outputs (window ++ tail) a = true →
        (project m []).cells a = some 4) ∧
      ∀ k, ContainsPivots (demands S m window) k →
        k - (S - ((List.range S).map (· + 1)).countP
          (sealed p.outputs (window ++ tail))) ≤ importCount S window := by
  obtain ⟨_, _, _, terminal, cost, run, collect⟩ := unpack_valid p hv
  rw [split] at run
  obtain ⟨m, c, prefixRun, suffixRun⟩ := runOps_append pre (window ++ tail) run
  obtain ⟨nextMem, nextCost, windowRun, _⟩ := runOps_append window tail suffixRun
  obtain ⟨len, _, get⟩ := collectOutputs_props p.outputs collect
  have readOutput (a : Nat) (done : sealed p.outputs (window ++ tail) a = true) :
      ∃ i : Fin 16, memGet m a = some (nthDef [] (expectedMatmulOutputs 4) i.val) := by
    obtain ⟨out, permanent⟩ := of_decide_eq_true done
    obtain ⟨i, hi, addr⟩ := exists_nthDef_of_mem 0 p.outputs out
    have idx : i < 16 := by rw [expectedMatmulOutputs4_len] at len; omega
    refine ⟨⟨i, idx⟩, ?_⟩
    rw [← runOps_not_dst_eq (window ++ tail) suffixRun permanent, ← addr]
    exact get i hi
  refine ⟨m, c, prefixRun, ?_, ?_⟩
  · intro a done
    obtain ⟨i, atCut⟩ := readOutput a done
    simp [project, atCut, units_output i]
  · intro k pivots
    have validAtCut := runOps_preserves_validDeg pre prefixRun
      (fun x v h => (initMem_validDeg_and_qZero p.inputs x v h).1)
    apply reserved_cells_budget _ windowRun validAtCut _ pivots
    intro a v done present
    obtain ⟨i, atCut⟩ := readOutput a done
    rw [atCut, Option.some.injEq] at present
    rw [← present]
    exact output_linear i

/-- A multiply that reads an unreplaced earlier product has zero alternating
part. The intervening instructions may read that address or overwrite others. -/
theorem product_read_before_overwrite {m first mid last : Mem}
    {cost firstCost midCost lastCost d a b dst x y : Nat} {between : List Inst}
    (valid : ∀ addr v, memGet m addr = some v → ValidDeg v)
    (product : stepInst m cost (.mul d a b) = some (first, firstCost))
    (run : runOps first firstCost between = some (mid, midCost))
    (kept : d ∉ between.map instDst)
    (read : x = d ∨ y = d)
    (next : stepInst mid midCost (.mul dst x y) = some (last, lastCost)) :
    (project last []).cells dst = some 0 := by
  have firstDeg := stepInst_preserves_validDeg valid product
  have midDeg := runOps_preserves_validDeg between run firstDeg
  obtain ⟨u, v, w, atU, atV, mul, rfl⟩ := stepInst_mul_inv product
  have linearZero := (polyMulChecked_props (valid a u atU) (valid b v atV) mul).2.1
  have atMid := runOps_not_dst_eq between run kept
  rw [memGet_memSet_eq] at atMid
  obtain ⟨u', v', w', atU', atV', mul', rfl⟩ := stepInst_mul_inv next
  have form := (polyMulChecked_props (midDeg x u' atU') (midDeg y v' atV') mul').2.2.1
  have zero : qOfPoly w' = qZero := by
    rcases read with rfl | rfl
    · rw [atMid, Option.some.injEq] at atU'
      rw [form, ← atU', linearZero]
      funext i j
      simp [wedge, vZero, qZero, bxor]
    · rw [atMid, Option.some.injEq] at atV'
      rw [form, ← atV', linearZero]
      funext i j
      simp [wedge, vZero, qZero, bxor]
  simp [project, memGet_memSet_eq, (units_eq_zero (qOfPoly w')).mpr zero]

end Matmul4x4.Proofs.FinalizedOperandWindows
