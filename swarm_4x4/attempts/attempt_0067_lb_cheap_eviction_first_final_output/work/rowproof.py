from pathlib import Path
p=Path('candidate/lean/Matmul4x4/LowerBound.lean')
s=p.read_text()
a=s.index('set_option maxHeartbeats')
b=s.index('/-- Essential products',a)
lemma=s[a:b]
lemma=lemma.replace('private theorem small_tiers','private theorem residency_rows')
lemma=lemma.replace('96 ≤ 3*n₄+m₄+2*q₄','96 ≤ 3*n₄+m₄+q₄+2*(q₄-1)')
a2=lemma.index(' :\n\n    378')
lemma=lemma[:a2]+'''
    (hcap : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 378) :
    (n₄, m₄, q₄, e₄) = (28,11,1,12) ∨
    (n₄, m₄, q₄, e₄) = (28,12,0,13) ∨
    (n₄, m₄, q₄, e₄) = (28,12,1,12) ∨
    (n₄, m₄, q₄, e₄) = (28,13,0,13) ∨
    (n₄, m₄, q₄, e₄) = (28,13,1,12) := by
'''+lemma[lemma.index('  have hread'):]
s=s[:b]+lemma+s[b:]
s=s.replace('theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :\n    p.cost ≥ bestLBScore := by','''private theorem lower_bound_and_rows (p : Program) (hv : ValidMatmul4x4 p) :
    let init := List.zip p.inputs (symbolicInputs 4)
    let n := traceNonMulQZero 4 init p.ops
    let m := traceMulQZero 4 init p.ops
    let q := traceCount isQNonZero 4 init p.ops
    let e := exitReadsAbove 4 p
    bestLBScore ≤ p.cost ∧ (p.cost ≤ 436 →
      (n,m,q,e) = (28,11,1,12) ∨ (n,m,q,e) = (28,12,0,13) ∨
      (n,m,q,e) = (28,12,1,12) ∨ (n,m,q,e) = (28,13,0,13) ∨
      (n,m,q,e) = (28,13,1,12)) := by''')
s=s.replace('  have hoverlap := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol','''  have hsharp := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  have hoverlap (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      96 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
        2 * traceCount isQNonZero 4 initMem p.ops := by
    have h := hsharp hq
    dsimp only [initMem] at *
    omega''')
a=s.index('  unfold opsReadsAbove at hsmall')
s=s[:a]+'''  have hrows := residency_rows _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hread₀ hproduct hcover hjoint hcharged hapaired hcut3 hexit4 hspill hsharp
    hmix hcw9 hcopy4 hcopy9 hcharged9
  unfold opsReadsAbove at hsmall hrows htier hcw9 hcw16
  unfold bestLBScore
  dsimp only [prod, initMem] at *
  refine ⟨by omega, fun hcap => hrows (by omega)⟩

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  (lower_bound_and_rows p hv).1

/-- The four-cell projections of valid programs at the dispatch lower bound. -/
theorem matmul_4x4_residency_counts (p : Program) (hv : ValidMatmul4x4 p)
    (hcap : p.cost ≤ 436) :
    let init := List.zip p.inputs (symbolicInputs 4)
    let n := traceNonMulQZero 4 init p.ops
    let m := traceMulQZero 4 init p.ops
    let q := traceCount isQNonZero 4 init p.ops
    let e := exitReadsAbove 4 p
    (n,m,q,e) = (28,11,1,12) ∨ (n,m,q,e) = (28,12,0,13) ∨
      (n,m,q,e) = (28,12,1,12) ∨ (n,m,q,e) = (28,13,0,13) ∨
      (n,m,q,e) = (28,13,1,12) :=
  (lower_bound_and_rows p hv).2 hcap

end Matmul4x4.LowerBound
'''
p.write_text(s)
