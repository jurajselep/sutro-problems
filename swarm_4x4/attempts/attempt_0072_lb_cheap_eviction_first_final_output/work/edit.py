from pathlib import Path
folder = Path('candidate/lean/Matmul4x4/Proofs')
p = folder / 'LoomisWhitney.lean'
s = p.read_text()
a = s.index('theorem seg2_hybrid_span_with_scratch')
b = s.index('theorem seg2_hybrid_span (', a)
x = s[a:b]
x = x.replace('''ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) := by''', '''ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) ∧
      (∀ q l, (q, l) ∈ collectSeg2Hyb S mem_mid [] seg2 →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext)) := by''', 1)
a1 = x.index('  refine ⟨q_eff, gs2, qs2')
a2 = x.index('    let proj :=', a1)
x = x[:a1] + '''  have hreduce (q : QuadForm) (μ : NatVec) (hμ_supp : SuppLt H μ)
      (him1 : ImInSpan gs2 (qAdd q (hybQuad hyb μ))) :
      ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext) := by
''' + x[a2:].replace('(qOfPoly v)', 'q')
x += '''  refine ⟨q_eff, gs2, qs2, ?_, by simp [qs2, q_eff], ?_, ?_, ?_⟩
  · omega
  · have hgslen : gs2.length = kerBasis.length + qzAll.length := by simp [gs2]
    dsimp [q_eff, H, g2Pred, inGtS, written1, initMem] at hpart_H hH_le hqz_le hgslen ⊢
    omega
  · intro a v hm ha_dst
    obtain ⟨μ, hμ_supp, hq_sp⟩ := hfin_sp a v hm ha_dst
    exact hreduce (qOfPoly v) μ hμ_supp (hspan_wedges_im hq_sp)
  · intro q l h
    have hh : (q,l) ∈ hyb := List.mem_append_right _ h
    obtain ⟨k, hk, heq⟩ := exists_nthDef_of_mem (qZero, vZero) hyb hh
    obtain ⟨hq, _⟩ := hyb_unit hyb k hk
    rw [heq] at hq
    apply hreduce q (nvUnit k) (suppLt_unit hk)
    rw [hq, qAdd_self_lw]
    intro j
    exact inSpan_zero linXorMod gs2

'''
s = s[:a]+x+s[b:]
s = s.replace('hq, hqs, hgs, hspan⟩', 'hq, hqs, hgs, hspan, _⟩')
p.write_text(s)
p = folder / 'ResidentCut.lean'
s = p.read_text()
a = s.index('private theorem overlap (')
b = s.index('private theorem overlap_counts',a)
x = s[a:b]
x = x.replace('''Q2 ≤ traceCount isQNonZero S mid (i :: tail) ∧''','''Q2 ≤ traceCount isQNonZero S mid (i :: tail) ∧
      (∀ idx : Fin 16, S < nthDef 0 p.outputs idx.val →
        nthDef 0 p.outputs idx.val ∉ (i :: tail).map instDst →
        (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val),
          lOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) ∈
          collectSeg2Hyb S mid [] (i :: tail) →
        minDimLW (11 - q_eff) + q_eff ≤ S + Q2 + W2) ∧''')
x = x.replace('hqs2_len, hgs2_len, hgs2_im⟩','hqs2_len, hgs2_len, hgs2_im, himport⟩')
at = x.index('  -- Couple')
x = x[:at]+'''  have hextra (idx : Fin 16) (hcost : S < nthDef 0 p.outputs idx.val)
      (hnw : nthDef 0 p.outputs idx.val ∉ seg2.map instDst)
      (hi : (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val),
        lOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) ∈
        collectSeg2Hyb S mem_mid [] seg2) :
      minDimLW (11 - q_eff) ≤ gs2.length := by
    have hnot : idx ∉ outs := by
      intro h
      have hh := (List.mem_filter.mp h).2
      change decide (cheap idx) || decide (written idx) = true at hh
      have hnc : ¬ cheap idx := by dsimp [cheap]; omega
      have hnwr : ¬ written idx := hnw
      simp [hnc, hnwr] at hh
    have hcount := loomis_whitney_minDim (idx :: outs) qs2 gs2
      (show NoDup (idx :: outs) from ⟨hnot, noDup_filter _ (noDup_finList 16)⟩) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hm
        · rw [← expected_quad]
          exact himport _ _ hi
        · exact hout2_im j hm)
    have hlen' : 11 ≤ (idx :: outs).length := by simp only [List.length_cons, hlen]; omega
    rw [hqs2_len] at hcount
    exact Nat.le_trans (minDim_mono (by omega)) hcount
''' + x[at:]
x = x.replace('hQ2_le, ?_⟩','hQ2_le, ?_, ?_⟩')
x = x.replace('  · dsimp only [W2, Q2, W1, g1, g2, inGtS, initMem, written1] at *; omega','')
idx=x.index('  · dsimp only [W1, W2')
x=x[:idx]+'''  · intro idx ha hn hi
    have hd := hextra idx ha hn hi
    dsimp only [W2, Q2, g2, inGtS, initMem, written1]
    omega
'''+x[idx:]
s=s[:a]+x+s[b:]
s=s.replace('h1,he,h2,hQ,ht⟩','h1,he,h2,hQ,hextra,ht⟩')
s=s.replace('''((collectSeg2Hyb 4 mid [] (i :: tail)).length = 0 → 96 ≤ arrivals) := by''','''((collectSeg2Hyb 4 mid [] (i :: tail)).length = 0 → 96 ≤ arrivals) ∧
      (q ≤ 1 → ∀ idx : Fin 16, 4 < nthDef 0 p.outputs idx.val →
        nthDef 0 p.outputs idx.val ∉ (i :: tail).map instDst →
        (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val),
          lOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) ∈
          collectSeg2Hyb 4 mid [] (i :: tail) →
        96 ≤ arrivals) := by''')
s=s.replace('hpre,hqle,?_,?_,?_,?_,?_,?_,?_⟩','hpre,hqle,?_,?_,?_,?_,?_,?_,?_,?_⟩')
at=s.index('  all_goals\n    intro hq hr')
s=s[:at]+'''  case refine_8 =>
    intro hq idx ha hn hi
    have hd := hextra idx ha hn hi
    have hQsmall : (collectSeg2Hyb 4 mid [] (i :: tail)).length ≤ 1 := by omega
    change 24 ≤ 4 + W1 at h1
    have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;>
      rw [h] at he hd <;> (conv at hd => lhs; cbv) <;> omega
'''+s[at:]
s=s.replace('hresident,hexternal⟩','hresident,hexternal,hextra⟩')
# Update the existing wrapper's destructuring.
s=s.replace('_,_,_,_,_,hQ,ht,_,_,_,_,_,_,_⟩','_,_,_,_,_,hQ,ht,_,_,_,_,_,_,_,_⟩')
p.write_text(s)
