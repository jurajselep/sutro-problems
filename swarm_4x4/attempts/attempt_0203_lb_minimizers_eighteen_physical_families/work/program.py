"""Build the physical classification from the accepted all-program read-tier derivation."""
from pathlib import Path
root=Path(__file__).resolve().parent.parent
base=next(root.parent.glob('attempt_0171_*'))/'candidate/lean/Matmul4x4/LowerBound.lean'
s=base.read_text().replace('import Matmul4x4.Proofs.SurplusCounts','import Matmul4x4.Proofs.Cap448FamilyCounts',1)
s=s.replace('namespace Matmul4x4.LowerBound','namespace Matmul4x4.Proofs.Cap448FamilyProgram').replace('end Matmul4x4.LowerBound','end Matmul4x4.Proofs.Cap448FamilyProgram')
s=s.replace("open Matmul4x4.Spec", "open Classical\nopen Matmul4x4.Spec",1)
i=s.index('/-- Essential products');j=s.index('  obtain ⟨hlen_in',i)
s=s[:i]+'''/-- Every program at cost at most 448 has one of eighteen physical endpoint profiles.
The product list and its distinct endpoint count belong to the given program. -/
theorem program_families (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost ≤ 448) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) := by
  dsimp only
'''+s[j:]
s=s.replace('  by_cases reached : 447 ≤ p.cost\n  · exact reached\n','')
s=s.replace(' + r₉ ≤ 385', ' + r₉ ≤ 387')
i=s.index('  apply False.elim');s=s[:i]+'''  let ws := collectEssMulWedgesExact initMem p.ops p.outputs
  let vertices := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
  have vmin (ys : List LinVec) (cov : ∀ w ∈ ws, w.1∈ys ∧ w.2∈ys) : vertices ≤ ys.length :=
    SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd ys cov
  obtain ⟨ks,hks,hcov⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hphys := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger ws ks frequent
    (ExactProducts.spans_outputs p hrun hcol) hcov hnd hfreq
  obtain ⟨k4,cover4,bound4⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  obtain ⟨k9,cover9,bound9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  obtain ⟨full,cheap,hfull,hcheap,both⟩ := CheapScan.combined_cover 9 p hrun
  have dv4 := vmin k4 cover4
  have dv9 := vmin k9 cover9
  have dvf := vmin full hfull
  have dvc := vmin cheap hcheap
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  obtain ⟨full4,cheap4,hfull4,hcheap4,both4⟩ := CheapScan.combined_cover 4 p hrun
  have df4 := vmin full4 hfull4
  have dc4 := vmin cheap4 hcheap4
  have hcopyR9 := (SmallProductTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).1
  have hcopyR4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).1
  refine ⟨frequent,hnd,hfreq,?_⟩
  apply Cap448FamilyCounts.classify frequent.length (traceNonMulQZero 0 initMem p.ops)
    (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
    (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
    prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G vertices
  · exact htouched 1
  · exact htouched 4
  · exact hcut3
  · exact hexit4
  · dsimp only [initMem] at *; omega
  · exact hcw9
  · omega
  · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
  · dsimp only [prod,cancels,initMem,H,G] at hhall4 hI ⊢; omega
  · dsimp only [prod,cancels,initMem,H,G,r₉] at hhallS9 hI hbudget9 ⊢; omega
  · omega
  · dsimp only [G]; omega
  · dsimp only [G]; omega
  · exact hI
  · dsimp only [prod, cancels, initMem, H] at hpaired4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hcombined4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hcombined9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
  · dsimp only [prod, initMem, H] at hcopyR4 hrecs_32 ⊢; omega
  · dsimp only [prod, initMem, H,r₉] at hcopyR9 hrecs_32 hbudget9 ⊢; omega
  · dsimp only [vertices,H,ws,prod] at hphys hks ⊢; omega
  · dsimp only [initMem,cancels] at bound4 ⊢; omega
  · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
  · dsimp only [initMem,cancels] at both4 ⊢; omega
  · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
'''+s[s.index('  · exact hoverlap',i):]
i=s.index('  · by_cases vis :');s=s[:i]+'''  · by_cases vis : prod ≤ 38 ∨ 4*prod < 152+3*frequent.length+(frequent.length+3)/4
    · apply Or.inr
      have hl : 122+frequent.length+frequent.length/4 ≤ H := by
        unfold H SmallProductTierCovers.incidence
        rw [ite_eq_left vis]
        exact Nat.le_max_right _ _
      omega
    · exact Or.inl ⟨by dsimp only [G]; omega, by omega⟩

end Matmul4x4.Proofs.Cap448FamilyProgram
'''
(root/'candidate/lean/Matmul4x4/Proofs/Cap448FamilyProgram.lean').write_text(s)
