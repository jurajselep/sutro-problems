from pathlib import Path
import shutil
src=lambda n: next(Path('..').glob(f'attempt_{n:04d}_*'))
target=Path('candidate/lean/Matmul4x4')
old=Path('../../snapshots/snap_0100_adeae94f_cd402534/lean/Matmul4x4/Proofs')
for f in (src(144)/'candidate/lean/Matmul4x4/Proofs').glob('*.lean'):
    other=old/f.name
    if not other.exists() or f.read_bytes()!=other.read_bytes():
        shutil.copy2(f,target/'Proofs'/f.name)
shutil.copy2(src(142)/'candidate/lean/Matmul4x4/Proofs/StrictTierCovers.lean',target/'Proofs')
shutil.copy2(src(147)/'candidate/lean/Matmul4x4/Proofs/NearTierCovers.lean',target/'Proofs')
f=target/'LowerBound.lean'
s=(src(143)/'candidate/lean/Matmul4x4/LowerBound.lean').read_text()
s=s.replace('StrictCounts','SurplusCounts').replace('StrictTierCovers','NearTierCovers').replace('445','447').replace('≤ 383','≤ 385')
s=s.replace('dsimp only [H, G, NearTierCovers.incidence]', 'dsimp only [H, G, NearTierCovers.incidence, StrictTierCovers.incidence]')
s=s.replace('by simp only [H, NearTierCovers.incidence, ite_eq_left hx]; exact Nat.le_max_right _ _', '''by
        have hl := Nat.le_max_left (StrictTierCovers.incidence frequent.length prod)
          (if 4*prod < 152+3*frequent.length+(frequent.length+3)/4 then 122+frequent.length+frequent.length/4 else 0)
        dsimp only [H, NearTierCovers.incidence, StrictTierCovers.incidence, ite_eq_left hx] at hl ⊢
        omega''')
s=s[:s.index('  obtain ⟨full, cheap')]+s[s.index('  have htwo ('):]
s=s[:s.index('  obtain ⟨pairCover')]+'''  have hreserve := joint_quadratic_reads_reserved p hrun hcol
'''+s[s.index('  have hspill :='):]
s=s.replace('  · exact htouched 4\n  · omega\n','  · exact htouched 4\n').replace('  · dsimp only [initMem] at *; omega\n','  · dsimp only [initMem] at *; omega\n  · exact hcw9\n')
s=s.replace('  · omega\n  · omega\n  · omega\n  · dsimp only [G]', '  · omega\n  · dsimp only [G]')
s=s.replace('\nend Matmul4x4.LowerBound', '''
  · by_cases vis : 4*prod < 152+3*frequent.length+(frequent.length+3)/4
    · apply Or.inr
      have hl := Nat.le_max_right (StrictTierCovers.incidence frequent.length prod)
        (if 4*prod < 152+3*frequent.length+(frequent.length+3)/4 then 122+frequent.length+frequent.length/4 else 0)
      dsimp only [H, NearTierCovers.incidence, ite_eq_left vis] at hl ⊢
      omega
    · exact Or.inl (by dsimp only [G]; omega)

end Matmul4x4.LowerBound''')
f.write_text(s)
