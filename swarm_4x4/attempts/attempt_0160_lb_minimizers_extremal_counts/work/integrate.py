from pathlib import Path
f = Path('candidate/lean/Matmul4x4/LowerBound.lean')
s = f.read_text()
s = 'import Matmul4x4.Proofs.StrictTierCovers\n' + s
start = s.index('    (hrnd4')
end = s.index('\n\n    383', start)
s = s[:start]+'''    (k : Nat) (hfloor : 480 + 5*c ≤ 4*k) (hstrict : prod < 40 → 121 ≤ k)
    (hcombined4 : 2*k ≤ n₀ + m₄ + 36 + 2*d + 4*prod)
    (hpaired4 : k ≤ 4 + m₄ + n₁ + d + 2*prod)
    (hclean4 : 32 + 2*k ≤ c + 2*(4+m₄+n₀+d) + 4*prod)
    (hcreate4 : 28 + 2*k ≤ t₀ + m₄ + 2*prod)
    (hreserve4 : 88 + 2*k ≤ c + t₀ + n₀ + 2*m₄ + 2*prod)
    (hcharge4 : 29 + 2*k ≤ t₀ + m₄ + 2*prod ∨ 2*k ≤ n₀ + m₄ + 36 + 4*prod)
    (hcombined9 : 2*k ≤ n₀ + r₉ + c + 10 + 2*d + 4*prod)
    (hpaired9 : k + 22 ≤ r₉ + c + n₁ + d + 2*prod)
    (hclean9 : 76 + 2*k ≤ 3*c + 2*(r₉+n₀+d) + 4*prod)
    (hcreate9 : 54 + 2*k ≤ t₀ + r₉ + c + 2*prod)
    (hreserve9 : 140 + 2*k ≤ 3*c + t₀ + n₀ + 2*r₉ + 2*prod)
    (hcreationCharge9 : 55 + 2*k ≤ t₀ + r₉ + c + 2*prod ∨
      2*k ≤ n₀ + r₉ + c + 10 + 4*prod) :'''+s[end:]
s = s.replace('    383 ≤','    384 ≤').replace(':= 444', ':= 445')
start = s.index('  unfold RoundedCovers.incidence at')
end = s.index('\n/-- Essential products', start)
s = s[:start]+'  -- INTEGER CERTIFICATE\n  sorry\n'+s[end:]
start = s.index('  obtain ⟨hround4')
end = s.index('  unfold opsReadsAbove at hsmall', start)
s = s[:start]+'''  let k := StrictTierCovers.incidence frequent.length prod
  have hfloor : 480 + 5*frequent.length ≤ 4*k := by
    have h := Nat.le_max_left (120 + frequent.length + (frequent.length+3)/4)
      (if prod < 40 then 121 else 120)
    change _ ≤ 4 * max _ _
    omega
  have hstrict (hp : prod < 40) : 121 ≤ k := by
    unfold k StrictTierCovers.incidence
    rw [if_pos hp]
    exact Nat.le_max_right _ _
  obtain ⟨hcombined4, hp4, hclean4⟩ :=
    StrictTierCovers.at_tier 4 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9, hp9, hclean9⟩ :=
    StrictTierCovers.at_tier 9 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hres4, hcr4, hch4⟩ :=
    StrictTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hres9, hcr9, hch9⟩ :=
    StrictTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq
  change 2*k ≤ _ at hcombined4 hcombined9
  change k ≤ _ at hp4 hp9
  change 32+2*k ≤ _ at hclean4 hclean9
  change 32+2*k+2*(buildCreations initMem [] p.ops).length ≤ _ at hres4 hres9
  change 2*k+2*(buildCreations initMem [] p.ops).length ≤ _ at hcr4 hcr9
  change (2*k+2*(buildCreations initMem [] p.ops).length < _ ∨ 2*k ≤ _) at hch4 hch9
  dsimp only at hcombined4 hp4 hclean4 hcombined9 hp9 hclean9 hres4 hres9 hcr4 hcr9 hch4 hch9
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hread₀ hproduct hcover hjoint hcharged hapaired hcut3 hexit4 hspill hoverlap
    hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve hreserve hdual hpaired9 hhall hhall9 htwo
    k hfloor hstrict
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hch4.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hch9.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
'''+s[end:]
s = s.replace('import Matmul4x4.Proofs.RoundedCovers\n','')
Path('work/LowerBound.template').write_text(s)
