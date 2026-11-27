from pathlib import Path
p=Path("candidate/lean/Matmul4x4/Proofs/CreationCluster.lean")
s=Path("../../lean_proj/Matmul4x4/Proofs/CreationCluster.lean").read_text()
a=s.index('theorem weighted_plotkin_f16')
b=s.index('  let gForms',a)
c=s.index('  have hact_ex',b)
d=s.index('  have hwt_ge_32',c)
e=s.index('  have hplotkin_w',d)
f=s.index('  have hglen',e)
g=s.index('/-- Sublist',f)
head="""theorem weighted_plotkin_f16_allowance (gens : List (QuadForm × Nat)) (allowance : Nat)
    (hmask : ∀ mask, ImDimLe (comb quadXorMod (gens.map Prod.fst) mask)
                    (maskWeightedSum gens mask + allowance))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (gens.map Prod.fst) (cOut i j)) :
    480 ≤ 8 * sumList Prod.snd gens + 16 * allowance := by
"""
# Embed allowance directly into sum over all f, including zero
rank=s[d:e].replace('32 ≤ maskWeightedSum gens (fMask f) :=','32 ≤ maskWeightedSum gens (fMask f) + allowance :=').replace('hact_ex gens him (fMask f)','hmask (fMask f)')
end=s[f:g]
end=end.replace('maskWeightedSum gens (fMask f))','(maskWeightedSum gens (fMask f) + allowance))',1)
end=end.replace('fun f => maskWeightedSum gens (fMask f)','fun f => maskWeightedSum gens (fMask f) + allowance',1)
end=end.replace('  rw [hfMask_eq] at h480', '''  rw [sumList_add, sumList_const, show (finList 16).length = 16 by rfl, hfMask_eq] at h480
  rw [Nat.mul_comm allowance 16] at h480 <;> try omega''').replace('  omega\n\n','  all_goals omega\n\n')
orig=s[a:b]+s[c:d]+"""  have h := weighted_plotkin_f16_allowance gens 0 (by
    intro mask
    simpa using hact_ex gens him mask) hspan
  omega

"""
p.write_text(s[:a]+head+s[b:c]+rank+s[e:f]+end+orig+s[g:])
