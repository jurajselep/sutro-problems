from pathlib import Path
p=Path('candidate/lean/Matmul4x4/LowerBound.lean')
s=p.read_text()
a=s.index('/-- Essential products')
s=s[:a]+'''set_option maxHeartbeats 8000000 in
private theorem tight_row_excluded (c n₀ n₁ t₀ prod q₁ r₉ : Nat)
    (hc₄ : 28 ≤ c + 28) (hc₁ : 31 ≤ c + n₁)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀)
    (hq₁ : prod + 32 ≤ 2*q₁)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + 11 + q₁) + 6*prod)
    (hcover₄ : 656 + 3*c ≤ 2*t₀ + 2*n₀ + 44 + 4*prod)
    (hcover₉ : 760 ≤ 2*t₀ + 2*n₀ + 4*r₉ + c + 4*prod)
    (hmix : 185 ≤ t₀)
    (hcost : t₀ + (n₁ + prod + q₁) + (28 + 11 + 1 + 12) + r₉ ≤ 378) :
    False := by
  omega

'''+s[a:]
s=s.replace('''theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore := by''','''private theorem cost_and_tight_cut (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    p.cost ≥ bestLBScore ∧
      (p.cost ≤ 437 → traceNonMulQZero 4 m p.ops = 28 →
        traceMulQZero 4 m p.ops = 11 → traceCount isQNonZero 4 m p.ops = 1 →
        exitReadsAbove 4 p ≠ 12) := by''')
s=s.replace('''  have hoverlap := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol''','''  have hoverlapStrong := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  have hoverlap (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      96 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
        2 * traceCount isQNonZero 4 initMem p.ops := by
    have hh := hoverlapStrong hq
    dsimp only [initMem] at *
    omega''')
a=s.index('  unfold opsReadsAbove at hsmall')
s=s[:a]+'''  refine ⟨?_, ?_⟩
  · unfold opsReadsAbove at hsmall htier hcw9 hcw16 hspill25
    unfold bestLBScore
    dsimp only [prod, initMem] at *
    omega
  · intro hcost hn hm hq he
    have hslot := ResidentCut.tight_reader_reserves_slot p (S := 9) (by decide)
      hlen_in hpos_in hnd_in hrun hcol he hq (by change
        3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops ≤ 95; omega)
    have hbudget : 31 + traceMulQZero 9 initMem p.ops ≤ frequent.length + r₉ := by
      unfold opsReadsAbove
      dsimp only [initMem, r₉] at *
      have htouch9 := htouched 9
      omega
    have hcopy9' : 760 ≤ 2*opsReadsAbove 0 p + 2*traceNonMulQZero 0 initMem p.ops
          + 4*r₉ + frequent.length + 4*prod := by
      dsimp only [prod, initMem, r₉] at hc9 hbudget hrecs_32 ⊢
      omega
    have hcost' : opsReadsAbove 0 p + (traceNonMulQZero 1 initMem p.ops + prod +
        traceCount isQNonZero 1 initMem p.ops) + (28 + 11 + 1 + 12) + r₉ ≤ 378 := by
      unfold opsReadsAbove
      dsimp only [prod, initMem, r₉] at *
      unfold opsReadsAbove at htier hcw16 hspill25
      omega
    apply tight_row_excluded _ _ _ _ _ _ _ (by omega) (htouched 1) hread₀ hproduct hjoint hapaired
      hcopy4 hcopy9' (by omega) hcost'
    all_goals dsimp only [initMem] at hn hm hq he ⊢
    all_goals omega

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  (cost_and_tight_cut p hv).1

/-- At the certified floor, the tight one-read row cannot occur. -/
theorem no_tight_one_read_row (p : Program) (hv : ValidMatmul4x4 p)
    (hcost : p.cost ≤ 437) :
    let m := List.zip p.inputs (symbolicInputs 4)
    traceNonMulQZero 4 m p.ops = 28 → traceMulQZero 4 m p.ops = 11 →
      traceCount isQNonZero 4 m p.ops = 1 → exitReadsAbove 4 p ≠ 12 :=
  (cost_and_tight_cut p hv).2 hcost

end Matmul4x4.LowerBound
'''
p.write_text(s)
