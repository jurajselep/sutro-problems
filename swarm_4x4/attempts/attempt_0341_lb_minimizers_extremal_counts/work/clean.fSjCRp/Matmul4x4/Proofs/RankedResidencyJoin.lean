import Matmul4x4.Proofs.OriginalReadResidency
import Matmul4x4.Proofs.ProductWindowSpill

namespace Matmul4x4.Proofs.RankedResidencyJoin

open Matmul4x4.Spec Pigeonhole TierDecomp SpaceTime Algebra FourUse LoomisWhitney
open OriginalReadResidency ProductWindowSpill

/-- The residency path and the low-rank spill charge concern the same program
and the same pre-write source occurrences. Exit reads are counted separately. -/
theorem path_with_import_reserve (p : Program) (hv : ValidMatmul4x4 p)
    (capacity : Nat) (he : TierDecomp.exitReadsAbove 4 p = 12) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let s := observe capacity p.inputs p.outputs m [] (fun _ => 0) p.ops
    ∃ u, Path p.inputs p.outputs capacity s p.ops u ∧
      (∀ j, s.final j = false) ∧ (∀ j, u.credit j = 4) ∧ (∀ j, u.final j = true) ∧
      spilledProducts 4 m p.ops p.outputs +
        (if traceCount isQNonZero 4 m p.ops ≤ 2 then 1 else 0) ≤
        traceCount isQNonZero 4 m p.ops := by
  dsimp only
  obtain ⟨u, path, start, credits, done⟩ := program_maps capacity p hv
  refine ⟨u, path, start, credits, done, ?_⟩
  have spills := program_spills_le_reads 4 p hv
  dsimp only at spills
  have split := trace_rank_split 4 (List.zip p.inputs (symbolicInputs 4)) p.ops
  split
  · rename_i hq
    have importRead := ResidentCut.two_imports_require_high p hv he hq
    omega
  · omega

/-- A vacant or quadratic-free cell in the observed residency state forces
a separate high-rank import in the same suffix if at most two slow
quadratic reads remain. Live low-rank residues at that cut also pay. -/
theorem observed_cut_reserves_import (p : Program) (hv : ValidMatmul4x4 p)
    (he : TierDecomp.exitReadsAbove 4 p = 12)
    {pre tail : List Inst} (hops : p.ops = pre ++ tail)
    {mid : Mem} {mc : Nat}
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (mid, mc))
    (credit : Credits) (cell : Fin 4)
    (hq : traceCount isQNonZero 4 mid tail ≤ 2)
    (hcell : (observe 4 p.inputs p.outputs mid (pre.map instDst) credit tail).cells cell ≠
      some true) :
    (liveLow 4 mid (qLiveExactBefore mid tail p.outputs)).length +
        spilledProducts 4 mid tail p.outputs + 1 ≤ traceCount isQNonZero 4 mid tail := by
  obtain ⟨_, _, _, f, fc, hr, hc⟩ := unpack_valid p hv
  rw [hops] at hr
  obtain ⟨mid', mc', hp, ht⟩ := runOps_append pre tail hr
  rw [hpre] at hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
  have hdeg := runOps_preserves_validDeg pre hpre
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hd1 : 1 ≤ addr cell := by unfold addr; omega
  have hd4 : addr cell ≤ 4 := by have := cell.isLt; unfold addr; omega
  have hsmall : ImDimLe (qOfPoly ((memGet mid (addr cell)).getD [])) 0 := by
    change (memGet mid (addr cell)).map quad ≠ some true at hcell
    cases hget : memGet mid (addr cell) with
    | none =>
      have hz : qOfPoly [] = qZero := by
        funext i j
        simp [qOfPoly, qZero, coeffMod2]
      simpa only [Option.getD_none, hz] using imDimLe_zero
    | some v =>
      have hz : qOfPoly v = qZero := by
        apply Classical.byContradiction
        intro hn
        apply hcell
        simp [hget, quad, isQNonZero, hn]
      rw [Option.getD_some, hz]
      exact imDimLe_zero
  exact suffix_spills_reserving_import p ht hc he hdeg hd1 hd4 hsmall (by omega)

end Matmul4x4.Proofs.RankedResidencyJoin
