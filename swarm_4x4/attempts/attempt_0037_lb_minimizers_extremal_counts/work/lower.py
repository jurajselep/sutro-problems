from pathlib import Path
s = Path("candidate/lean/Matmul4x4/LowerBound.lean").read_text()
s = s.replace("import Matmul4x4.Proofs.CheapForms",
              "import Matmul4x4.Proofs.CheapForms\nimport Matmul4x4.Proofs.WeightedQuadratic")
a = Path("work/Arithmetic.lean").read_text().split("\n\n", 1)[1]
a = a.replace("example ", "private theorem small_tiers ")
a = a.replace("    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap", "    (hcheap")
s = s[:s.index("private theorem small_tiers")] + a + "\n" + s[s.index("/-- Essential products"):]
s = s.replace(":= 425", ":= 426")
start = s.index("  have hlive")
end = s.index("  have hcover", start)
s = s[:start] + s[end:]
start = s.index("  have hsmall")
end = s.index("  unfold opsReadsAbove at hsmall", start)
s = s[:start] + """  have hpot_final : lowPot finalMem p.outputs = 0 := by
    unfold lowPot
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hlive, hlow⟩ := mem_filter_imp _ ha
    have hout := (mem_dedupNat _).mp hlive
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.outputs hout
    obtain ⟨v, hm, _, hdim⟩ := (of_decide_eq_true hlow : isLowCell finalMem _)
    have hfinal := hnth_out idx hidx
    rw [hfinal] at hm
    cases Option.some.inj hm
    have hidx16 : idx < 16 := by omega
    have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx) = cOutIdx ⟨idx, hidx16⟩ := by
      have : idx = 4 * (idx / 4) + idx % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx / 4, by omega⟩ ⟨idx % 4, by omega⟩
    rw [hq] at hdim
    exact cOutIdx_not_imDimLe_7 ⟨idx, hidx16⟩ (imDimLe_mono (by omega) hdim)
  have hweighted := qLive_weighted_telescoping p.ops initMem finalMem 0 opsCost p.outputs []
    hrun hvd0 hseen0
  have hhigh := (creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs).2
  have hw : 2 * prod + 64 ≤ traceCount isQNonZero 0 initMem p.ops +
      2 * traceCount isQNonZero 1 initMem p.ops := by
    dsimp only [prod, initMem] at *
    omega
  have hsplit : opsReadsAbove 0 p = traceNonMulQZero 0 initMem p.ops +
      traceMulQZero 0 initMem p.ops + traceCount isQNonZero 0 initMem p.ops := by
    unfold opsReadsAbove
    dsimp only [initMem]
    omega
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hcut hread₀ hcover hsplit hm0 (by
      dsimp only [initMem] at *
      omega) hw
""" + s[end:]
Path("work/LowerBound.lean").write_text(s)
