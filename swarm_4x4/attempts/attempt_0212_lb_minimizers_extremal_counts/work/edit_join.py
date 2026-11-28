from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/FiveFamilyProgram.lean')
s=p.read_text()
s='import Matmul4x4.Proofs.FourCellHall\n'+s
s=s.replace('  refine ⟨frequent,hnd,hfreq,?_⟩\n  apply FiveFamilyCounts.classify', '  have family : FiveFamilyCounts.Family prod frequent.length vertices := by\n    apply FiveFamilyCounts.classify')
start=s.index('    apply FiveFamilyCounts.classify')
end=s.index('\nend Matmul4x4.Proofs.FiveFamilyProgram')
lines=s[start:end].splitlines()
s=s[:start]+lines[0]+'\n'+'\n'.join('  '+line if line else '' for line in lines[1:])+'''
  obtain ⟨z4, cov4, cap4⟩ := FourCellHall.compressed_cover 4 (by decide) p hlen_in hpos_in hnd_in hrun hcol
  obtain ⟨z9, cov9, cap9⟩ := FourCellHall.compressed_cover 9 (by decide) p hlen_in hpos_in hnd_in hrun hcol
  have limit4 := vmin z4 cov4
  have limit9 := vmin z9 cov9
  have touch4 := htouched 4
  have touch9 := htouched 9
  have cover4short : traceNonMulQZero 4 initMem p.ops < 28 →
      vertices + 3 ≤ 4 + traceMulQZero 4 initMem p.ops +
        traceNonMulQZero 1 initMem p.ops + cancels := by
    intro short
    dsimp only [initMem, cancels] at *
    simp only [Nat.reduceSub, ite_eq_left short] at cap4
    omega
  have cover9tight (hc : frequent.length ≤ 3) :
      vertices + 22 ≤ traceNonMulQZero 1 initMem p.ops + r₉ + cancels := by
    dsimp only [initMem, r₉, cancels] at *
    unfold opsReadsAbove
    simp only [Nat.reduceSub] at cap9 touch9
    by_cases short : traceNonMulQZero 9 (List.zip p.inputs (symbolicInputs 4)) p.ops < 23
    · simp only [ite_eq_left short] at cap9
      omega
    · simp only [ite_eq_right short, Nat.add_zero] at cap9
      omega
  refine ⟨frequent, hnd, hfreq, ?_⟩
  have hc : frequent.length ≤ 3 := by
    rcases family with f | f | f | f | f <;> omega
  have cover9tight := cover9tight hc
  refine Or.inl ?_
  have reserve1 : prod + 2*cancels + 32 ≤ 2*traceCount isQNonZero 1 initMem p.ops := by
    dsimp only [prod, cancels, initMem] at hreserve ⊢
    omega
  have spill4 : 13 ≤ traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p := by
    dsimp only [initMem] at *
    omega
  rcases family with f | f | f | f | f
  · exact f
  all_goals obtain ⟨hp,hc',hv'⟩ := f
  all_goals
    change 28 ≤ frequent.length + traceNonMulQZero 4 initMem p.ops at touch4
    have t1 : 31 ≤ frequent.length + traceNonMulQZero 1 initMem p.ops := htouched 1
    have cv4 : vertices ≤ 4 + traceMulQZero 4 initMem p.ops +
        traceNonMulQZero 1 initMem p.ops + cancels := by
      dsimp only [initMem, cancels] at *
      omega
    by_cases short : traceNonMulQZero 4 initMem p.ops < 28
    · have compressed := cover4short short
      omega
    · omega
''' +s[end:]
p.write_text(s)
