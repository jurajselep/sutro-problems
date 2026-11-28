from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/LoomisWhitney.lean')
s=p.read_text()
start=s.index('theorem loomis_whitney_quotient')
end=s.index('theorem loomis_whitney_minDim',start)
theorem=s[start:end]
header=theorem[:theorem.index(' := by\n')]
helper='''/-- Coefficient positions from the output list inside the pivot rectangle. -/
def targetPairs (outs : List (Fin 16)) (rows cols : List Nat) : List (Nat × Nat) :=
  (rectPairs rows cols).filter (fun ij => (outs.map Fin.val).contains (4 * ij.1 + ij.2))

private theorem matOfQuadNat_comb_off {i j : Nat} (hi : i < 4) (hj : j < 4)
    (outs : List (Fin 16)) (y : Nat) (hoff : 4*i+j ∉ outs.map Fin.val) :
    matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i j = false := by
  induction outs generalizing y with
  | nil => exact matOfQuadNat_zero _ _
  | cons o os ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hoff
    have hb : matOfQuadNat (cOutIdx o) i j = false := by
      unfold matOfQuadNat
      rw [ite_eq_left ⟨hi,hj⟩]
      have h := evalCOutPivot_cOutList o.val (4*i+j) o.isLt (by omega)
      unfold cOutList at h
      rw [nthDef_finList_map qZero cOutIdx o, beq_false_of_ne' (Ne.symm hoff.1)] at h
      exact h
    simp only [List.map_cons, comb]
    by_cases h : (y % 2 == 1) = true
    · rw [ite_eq_left h, matOfQuadNat_add, hb, ih _ hoff.2]
      rfl
    · rw [ite_eq_right h, ih _ hoff.2]

'''
theorem=theorem.replace('theorem loomis_whitney_quotient','theorem loomis_whitney_target_quotient',1)
theorem=theorem.replace('∃ a b : Nat, a ≤ 4 ∧ b ≤ 4 ∧ outs.length ≤ qs.length + a * b ∧ 4 * a + 4 * b ≤ gs.length',
'''∃ rows cols : List Nat, rows.length ≤ 4 ∧ cols.length ≤ 4 ∧
      outs.length ≤ qs.length + (targetPairs outs rows cols).length ∧
      4 * rows.length + 4 * cols.length ≤ gs.length''',1)
i=theorem.index('  let rPairs := rectPairs')
j=theorem.index('  let phi',i)
theorem=theorem[:i]+'''  let rPairs := targetPairs outs colPivs rowPivs
'''+theorem[j:]
i=theorem.index('  have hc_le : c ≤ q_len')
j=theorem.index('    · intro y1 y2',i)
theorem=theorem[:i]+theorem[i:j].replace('a * b','rPairs.length').replace('      rw [hrPairs_len] at h2\n','')+theorem[j:]
theorem=theorem.replace('''        have hij := encodePairs_inj_on hr_eq (i, j) (mem_rectPairs hi hj)
        dsimp [My]; rw [hq_xor, matOfQuadNat_add, hij, bxor_self]''','''        by_cases hon : 4*i+j ∈ outs.map Fin.val
        · have hp : (i,j) ∈ rPairs := by
            apply List.mem_filter.mpr
            exact ⟨mem_rectPairs hi hj, List.contains_iff_mem.mpr hon⟩
          have hij := encodePairs_inj_on hr_eq (i, j) hp
          dsimp [My]; rw [hq_xor, matOfQuadNat_add, hij, bxor_self]
        · exact matOfQuadNat_comb_off (hd_col.2.2.1 i hi) (hd_row.2.2.1 j hj) _ _ hon''')
theorem=theorem.replace('  exact ⟨a, b, ha4, hb4, hc_le, h4ab_le_gs⟩',
'''  exact ⟨colPivs,rowPivs,hd_col.1 ▸ ha4,hd_row.1 ▸ hb4,hc_le,
    hd_col.1 ▸ hd_row.1 ▸ h4ab_le_gs⟩''')
wrapper=header+''' := by
  obtain ⟨rows,cols,hr,hc,ho,hg⟩ := loomis_whitney_target_quotient outs qs gs hnd him
  have hp := List.length_filter_le (fun ij : Nat × Nat =>
    (outs.map Fin.val).contains (4 * ij.1 + ij.2)) (rectPairs rows cols)
  rw [rectPairs_len] at hp
  exact ⟨rows.length,cols.length,hr,hc,
    Nat.le_trans ho (Nat.add_le_add_left hp _),hg⟩

'''
p.write_text(s[:start]+helper+theorem+wrapper+s[end:])
