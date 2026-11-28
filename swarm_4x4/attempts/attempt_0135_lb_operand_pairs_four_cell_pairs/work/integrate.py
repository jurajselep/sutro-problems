from pathlib import Path
p = Path("candidate/lean/Matmul4x4/LowerBound.lean")
s = p.read_text()
a = s.index("set_option maxHeartbeats")
b = s.index("/-- Essential products")
scalar = s[a:b]
sig = scalar[:scalar.index("    382 ≤")]
sig = sig.replace("private theorem small_tiers", "private theorem small_tier_frontier").replace("r₉ d : Nat", "r₉ d z a clean : Nat")
sig = sig.replace("(htwo : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄) :", """(htwo : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)
    (hcost : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 382)
    (hz : n₀ + 3*prod + 32 + z ≤ t₀)
    (hfull₄ : 240 + 2*((5*c+3)/4) ≤ n₀+m₄+36+z+4*prod)
    (hfull₉ : 240 + 2*((5*c+3)/4) ≤ n₀+r₉+c+10+z+4*prod)
    (htouch : 32 ≤ clean + a)
    (hnew₄ : 240 + 2*((5*c+3)/4) + a ≤ 2*(4+m₄+n₀)+z+4*prod)
    (hnew₉ : 240 + 2*((5*c+3)/4) + a ≤ 2*(r₉+c+n₀-22)+z+4*prod)
    (hclean₉ : 240 + 2*((5*clean+3)/4) + a ≤ 2*(r₉+c+n₀-22)+z+4*prod) :""")
body = scalar[scalar.index('  have hread'):]
body = body.replace('  by_cases hq', '''  have hr : 22 ≤ r₉ + c + n₀ := by omega
  have hhall₄' : 264 + c ≤ 2*(m₄+n₀)+z+4*prod := by omega
  by_cases hq''')
# The mixed clean/frequent rounded inequality uses the tier-nine clean cover.
body = body.replace("  have hhall₄' : 264 + c ≤ 2*(m₄+n₀)+z+4*prod := by omega\n","")
s = s[:b] + sig + "    prod = 36 ∧ z = 0 ∧ a = 32 ∧ clean = 0 := by\n" + body + s[b:]
s = s.replace("theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :\n    p.cost ≥ bestLBScore := by", """theorem cost_and_operand_frontier (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    p.cost ≥ bestLBScore ∧ (p.cost ≤ 443 →
      (collectEssMulWedgesExact m p.ops p.outputs).length = 36 ∧
      QuadraticReserve.cancellationAt 0 m p.ops = 0 ∧
      traceAddSubQZero m p.ops = 32) := by""")
s = s.replace("  unfold bestLBScore\n  dsimp only [prod, initMem] at *\n  omega", """  constructor
  · unfold bestLBScore
    dsimp only [prod, initMem] at *
    omega
  · intro hcap
    let z := QuadraticReserve.cancellationAt 0 initMem p.ops
    have hz₀ := QuadraticReserve.reserve_zero p hrun hcol
    have hz : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 + z ≤ opsReadsAbove 0 p := by
      unfold opsReadsAbove
      dsimp only [prod, initMem, z] at *
      omega
    have hfull_at (S : Nat) :
        240 + 2*((5*frequent.length+3)/4) ≤ traceNonMulQZero 0 initMem p.ops +
          traceMulQZero S initMem p.ops + 32 + S + z + 4*prod := by
      obtain ⟨ff,cc,hf,hcc,hcost⟩ := CheapScan.combined_cover_at S 0 (by decide) p hrun
      have hf' := FreshForms.frequent_operand_cover _ ff frequent hspan hf hnd hfreq
      have hc' := FreshForms.frequent_operand_cover _ cc frequent hspan hcc hnd hfreq
      dsimp only [prod, initMem, z] at *
      omega
    have hfull4 := hfull_at 4
    have hfull9 : 240 + 2*((5*frequent.length+3)/4) ≤ traceNonMulQZero 0 initMem p.ops +
        r₉ + frequent.length + 10 + z + 4*prod := by
      have h := hfull_at 9
      omega
    obtain ⟨cc₄,hcc₄,hcost₄⟩ := CheapScan.hall_cover_at 4 0 (by decide) p hrun
    obtain ⟨cc₉,hcc₉,hcost₉⟩ := CheapScan.hall_cover_at 9 0 (by decide) p hrun
    obtain ⟨clean,htouch,hclean⟩ := CleanBasis.cover p hlen_in hrun hcol cc₉ hcc₉
    have hinc₄ := FreshForms.frequent_operand_cover _ cc₄ frequent hspan hcc₄ hnd hfreq
    have hinc₉ := FreshForms.frequent_operand_cover _ cc₉ frequent hspan hcc₉ hnd hfreq
    have hnew₄ : 240 + 2*((5*frequent.length+3)/4) + traceAddSubQZero initMem p.ops ≤
        2*(4 + traceMulQZero 4 initMem p.ops + traceNonMulQZero 0 initMem p.ops) + z + 4*prod := by
      dsimp only [prod, initMem, z] at *
      omega
    have hnew₉ : 240 + 2*((5*frequent.length+3)/4) + traceAddSubQZero initMem p.ops ≤
        2*(r₉ + frequent.length + traceNonMulQZero 0 initMem p.ops - 22) + z + 4*prod := by
      dsimp only [prod, initMem, z] at *
      omega
    have hclean₉ : 240 + 2*((5*clean+3)/4) + traceAddSubQZero initMem p.ops ≤
        2*(r₉ + frequent.length + traceNonMulQZero 0 initMem p.ops - 22) + z + 4*prod := by
      dsimp only [prod, initMem, z] at *
      omega
    have hsum : opsReadsAbove 0 p +
        (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
        (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
          traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 382 := by
      unfold opsReadsAbove
      dsimp only [prod, initMem, r₉] at *
      omega
    obtain ⟨hp, hzero, ha, _⟩ := small_tier_frontier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (htouched 0) (htouched 1) (htouched 4) hread₀ hproduct hcover hjoint hcharged
      hapaired hcut3 hexit4 hspill hoverlap hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve
      hreserve hdual hpaired9 hhall hhall9 htwo hsum hz hfull4 hfull9 htouch hnew₄ hnew₉ hclean₉
    exact ⟨hp, hzero, ha⟩

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  (cost_and_operand_frontier p hv).1""")
p.write_text(s)
