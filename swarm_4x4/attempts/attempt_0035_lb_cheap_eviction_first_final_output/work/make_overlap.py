from pathlib import Path
src=Path('candidate/lean/Matmul4x4/Proofs/LoomisWhitney.lean').read_text()
src=src[src.index('theorem two_seg_loomis_whitney'):src.index('/-- Flagship Tier-4')]
src=src.replace('theorem two_seg_loomis_whitney (S k : Nat) (hk : k ≤ 16)', 'private theorem overlap (S : Nat)')
src=src.replace('minDimLW k','minDimLW 7').replace('((16 - k) - q_eff)','(10 - q_eff)')
src=src.replace('  obtain ⟨seg1, seg2, hops_eq, hlen_unw1, hlen_wr2⟩ := exists_output_split p hrun hcol k hk','''  obtain ⟨seg1, i, tail, hops_eq, hlen_unw1, hlen_unwTail⟩ := before_seventh p hrun hcol
  let seg2 := i :: tail
  have hlen_wr2 : (writtenOutIdxs p.outputs seg2).length = 10 := by
    have hp := outIdxs_partition_len p.outputs seg2
    change (unwrittenOutIdxs p.outputs seg2).length = 6 at hlen_unw1
    omega''')
# preserve all prefix work, but use outputs already present at the cut plus next write
a=src.index('  have hout1_im')
b=src.index('  -- Segment 2 bound:')
src=src[:a]+'''  have hspan_prefix : ∀ idx ∈ unwrittenOutIdxs p.outputs tail,
      ∃ q_ext, InSpan quadXorMod [] q_ext ∧ ImInSpan gs1 (qAdd (cOutIdx idx) q_ext) := by
    intro idx hidx
    let a := nthDef 0 p.outputs idx.val
    have hnin : a ∉ tail.map instDst := of_decide_eq_true (mem_filter_imp _ hidx).2
    have hv := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
    change memGet finalMem a = _ at hv
    refine ⟨qZero, inSpan_zero quadXorMod [], ?_⟩
    rw [qadd_zero, ← expected_quad idx]
    by_cases he : a = instDst i
    · change runOps mem_mid cost_mid (i :: tail) = _ at hrun2
      unfold runOps at hrun2
      cases hs : stepInst mem_mid cost_mid i with
      | none => simp [hs] at hrun2
      | some z =>
        obtain ⟨next, cost⟩ := z
        rw [hs] at hrun2
        rw [runOps_not_dst_eq tail hrun2 hnin, he] at hv
        have hn : isMulInst i = false := by
          cases i with
          | copy | add | sub => rfl
          | mul d s t =>
            obtain ⟨u,v,w,hu,hv',hw,rfl⟩ := stepInst_mul_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            have hd := runOps_preserves_validDeg seg1 hrun1
              (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
            have hq := (polyMulChecked_props (hd _ _ hu) (hd _ _ hv') hw).2.2.1
            rw [hv, expected_quad idx] at hq
            exact False.elim (cOutIdx_not_imDimLe_7 idx (hq ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))
        exact mixed_nil (mixed_of_step hs (fun a v _ hm => mix_of_im (hgs1_im a v hm)) hn hv)
    · have hn : a ∉ seg2.map instDst := by
        change a ∉ instDst i :: tail.map instDst
        simp [he, hnin]
      rw [runOps_not_dst_eq seg2 hrun2 hn] at hv
      exact hgs1_im _ _ hv
  have hlw1 := loomis_whitney_minDim (unwrittenOutIdxs p.outputs tail) [] gs1
    (noDup_filter _ (noDup_finList 16)) hspan_prefix
  simp only [hlen_unwTail, List.length_nil, Nat.sub_zero] at hlw1
'''+src[b:]
p=Path('work/lean/Matmul4x4/Proofs/ResidentCut.lean')
s=p.read_text().split('end Matmul4x4.Proofs.ResidentCut')[0]
p.write_text(s+Path('work/overlap.txt').read_text()+src+'end Matmul4x4.Proofs.ResidentCut\n')
