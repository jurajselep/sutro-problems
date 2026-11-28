from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/ProductWindowSpill.lean')
s=p.read_text()
i=s.index('private theorem read_high_pos')
s=s[:i]+'''/-- With four cheap outputs and at most two slow quadratic reads, reserve one
of those reads for a high-rank import. Disjoint pressured windows use only the
remaining low-rank reads or Hall credits for actual returns. -/
theorem valid_program_window_budget_reserving_import (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∀ (xs : List LinVec) (count : Nat), xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      ProductWindows 4 p.outputs [] m 0 p.ops count →
      2 * (xs.length + count + 1) + traceAddSubQZero m p.ops ≤
        2 * (4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
          cancellationReads m p.ops + traceCount isQNonZero 4 m p.ops) := by
  intro m xs count hnd hxs hw
  have hwindow := valid_program_window_budget 4 p hv xs count hnd hxs hw
  have hhigh := ResidentCut.two_imports_require_high p hv he hq
  have hsplit := trace_rank_split 4 m p.ops
  dsimp only [m] at *
  omega

/-- When all Hall credits are already used for distinct operands, even
overlapping pressured product windows must use a separate low-rank read
per product. One of the two slow quadratic reads is unavailable to them. -/
theorem valid_program_saturated_budget_reserving_import (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∀ (xs : List LinVec), xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      2 * (4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
        cancellationReads m p.ops) ≤ 2 * xs.length + traceAddSubQZero m p.ops →
      pressuredProducts 4 [] m p.ops p.outputs + 1 ≤ traceCount isQNonZero 4 m p.ops := by
  intro m xs hnd hxs hsat
  have hwindow := valid_program_saturated_budget 4 p hv xs hnd hxs hsat
  have hhigh := ResidentCut.two_imports_require_high p hv he hq
  have hsplit := trace_rank_split 4 m p.ops
  dsimp only [m] at *
  omega

'''+s[i:]
p.write_text(s)
