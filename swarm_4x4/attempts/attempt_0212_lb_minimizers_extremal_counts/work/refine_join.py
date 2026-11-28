from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/FiveFamilyProgram.lean')
s=p.read_text()
pos=s.index('/-- Every program')
s=s[:pos]+'''/-- The compressed supplies remove every positive-frequency family at cap 447. -/
private theorem compressed_family (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H vertices : Nat)
    (family : FiveFamilyCounts.Family prod c vertices)
    (touch1 : 31 ≤ c + n₁) (touch4 : 28 ≤ c + n₄)
    (cut4 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (exit4 : 12 ≤ e₄) (spill4 : 13 ≤ q₄ + e₄)
    (reserve0 : n₀ + 3*prod + d + 32 ≤ t₀)
    (reserve1 : prod + 2*d + 32 ≤ 2*q₁)
    (cap : n₁+n₄+m₄+q₄+t₀+prod+q₁+e₄+r₉ ≤ 386)
    (floor : c + (c+3)/4 + 120 ≤ H)
    (vis : prod ≤ 38 → 122+c+c/4 ≤ H)
    (tier9 : H + 22 ≤ c+n₁+2*prod+r₉+d)
    (hall4 : 2*H+24 ≤ c+2*n₀+2*m₄+4*prod+2*d)
    (hall9 : 2*H+76 ≤ 3*c+2*n₀+4*prod+2*r₉+2*d)
    (cv4 : n₄ < 28 → vertices+3 ≤ n₁+m₄+d+4)
    (cv9 : vertices+22 ≤ n₁+r₉+d) :
    FiveFamilyCounts.Family prod c vertices := by
  rcases family with f | f | f | f | f
  · exact Or.inl f
  all_goals
    exfalso
    obtain ⟨rfl,rfl,rfl⟩ := f
    have inc := floor
    all_goals try have small := vis (by decide)
    by_cases short : n₄ < 28
    · have compressed := cv4 short
      omega
    · omega

'''+s[pos:]
s=s.replace('    FiveFamilyCounts.Family prod c vertices := by\n  rcases family', '    prod = 36 ∧ c = 0 ∧ vertices = 50 := by\n  rcases family').replace('  · exact Or.inl f\n  all_goals','  · exact f\n  all_goals',1)
s=s[:s.index('  refine Or.inl ?_\n',s.index('  have cover9tight := cover9tight hc'))]+'''  refine Or.inl ?_
  have vis : prod ≤ 38 → 122+frequent.length+frequent.length/4 ≤ H := by
    intro small
    unfold H SmallProductTierCovers.incidence
    rw [ite_eq_left (Or.inl small)]
    exact Nat.le_max_right _ _
  apply compressed_family _ _ _ _ _ _ _ _ _ _ _ _ _ _ family
  · exact htouched 1
  · exact htouched 4
  · exact hcut3
  · exact hexit4
  · dsimp only [initMem] at *; omega
  · exact hqreserve
  · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
  · omega
  · exact hI
  · exact vis
  · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
  · exact cover4short
  · exact cover9tight

end Matmul4x4.Proofs.FiveFamilyProgram
'''
s=s.replace('    all_goals try have small := vis (by decide)','    try have small := vis (by decide)')
s=s.replace('    have inc := floor\n','')
p.write_text(s)
