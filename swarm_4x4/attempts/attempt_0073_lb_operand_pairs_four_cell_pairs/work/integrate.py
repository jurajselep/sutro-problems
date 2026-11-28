from pathlib import Path
p=Path("candidate/lean/Matmul4x4/LowerBound.lean")
s=p.read_text()
s="import Matmul4x4.Proofs.QuadraticReserve\n"+s
s=s.replace('(c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ : Nat)', '(c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d : Nat)')
s=s.replace('522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod) :','''522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 564 + c ≤ 4*(r₉+n₁+d)+8*prod) :''')
s=s.replace('378 ≤ t₀','379 ≤ t₀').replace(':= 437',':= 438')
i=s.index('  have hcharged9 :')
s=s[:i]+'''  let cancels := cancellationReads initMem p.ops
  have hreserve0 := QuadraticReserve.reserve p hrun hcol
  have hqreserve : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 + cancels ≤
      opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem, cancels] at *
    omega
  obtain ⟨full, cheap, hfull, hcheapCover, hboth⟩ := CheapScan.combined_cover 4 p hrun
  have hspan := ExactProducts.spans_outputs p hrun hcol
  have hfullInc := FreshForms.frequent_operand_cover _ full frequent hspan hfull hnd hfreq
  have hcheapInc := FreshForms.frequent_operand_cover _ cheap frequent hspan hcheapCover hnd hfreq
  have hdual : 960 + 10 * frequent.length ≤
      4 * (traceNonMulQZero 0 initMem p.ops + traceMulQZero 4 initMem p.ops + 36) +
        16 * prod + 8 * cancels := by
    dsimp only [prod, initMem, cancels] at hboth hfullInc hcheapInc ⊢
    omega
  obtain ⟨cover9, hcover9, hcost9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  have hinc9 := FreshForms.frequent_operand_cover _ cover9 frequent hspan hcover9 hnd hfreq
  have hpaired9 : 564 + frequent.length ≤
      4 * (r₉ + traceNonMulQZero 1 initMem p.ops + cancels) + 8 * prod := by
    dsimp only [prod, initMem, cancels, r₉] at hcost9 hinc9 hbudget9 ⊢
    omega
'''+s[i:]
s=s.replace('small_tiers _ _ _ _ _ _ _ _ _ _ _ (htouched', 'small_tiers _ _ _ _ _ _ _ _ _ _ _ _ (htouched')
s=s.replace('hmix hcw9 hcopy4 hcopy9 hcharged9\n', 'hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve hreserve hdual hpaired9\n')
p.write_text(s)
