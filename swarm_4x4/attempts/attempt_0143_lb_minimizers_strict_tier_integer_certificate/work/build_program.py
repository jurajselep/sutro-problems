from pathlib import Path
p=Path('candidate/lean/Matmul4x4/LowerBound.lean')
s=(Path('../../snapshots/snap_0100_adeae94f_cd402534/lean/Matmul4x4/LowerBound.lean')).read_text()
s='import Matmul4x4.Proofs.StrictCounts\nimport Matmul4x4.Proofs.StrictTierCovers\n'+s
s=s[:s.index('set_option maxHeartbeats')]+s[s.index('/-- Essential products'):].replace('bestLBScore : Nat := 443','bestLBScore : Nat := 445')
s=s[:s.index('  have hsmall :=')]
# Use the cost/validity lemmas needed for the new bound.
def trim(start,end):
    global s
    s=s[:s.index(start)]+s[s.index(end,s.index(start)):]
trim('  obtain ⟨hcheap, hcharge⟩', '  let prod :=')
trim('  have hjoint :=','  obtain ⟨pairCover')
trim('  have hcut3 :=','  have hspill :=')
trim('  have hcharged9 :','  have htwo (')
s=s[:s.index('  have hhall9 :')]
s+='''
  by_cases reached : 445 ≤ p.cost
  · exact reached
  have hcap : opsReadsAbove 0 p +
      (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
      (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
       traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 383 := by
    dsimp only [prod, initMem, r₉] at *
    unfold opsReadsAbove at hcw9 hcw16 hspill25 htier ⊢
    omega
  let H := StrictTierCovers.incidence frequent.length prod
  let G := (frequent.length + 3) / 4
  have hI : frequent.length + G + 120 ≤ H := by
    dsimp only [H, G, StrictTierCovers.incidence]
    omega
  have hP : 40 ≤ prod ∨ 121 ≤ H := by
    by_cases hx : prod < 40
    · exact Or.inr (by simp only [H, StrictTierCovers.incidence, ite_eq_left hx]; exact Nat.le_max_right _ _)
    · exact Or.inl (by omega)
  obtain ⟨hcombined4, hpaired4, hhall4⟩ :=
    StrictTierCovers.at_tier 4 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9, hpairS9, hhallS9⟩ :=
    StrictTierCovers.at_tier 9 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  have hcreate4 := (StrictTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).2.2
  have hcreate9 := (StrictTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).2.2
  apply False.elim
  apply StrictCounts.counts frequent.length (traceNonMulQZero 0 initMem p.ops)
    (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
    (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
    prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G
  · exact htouched 1
  · exact htouched 4
  · omega
  · exact hexit4
  · dsimp only [initMem] at *; omega
  · omega
  · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
  · omega
  · omega
  · omega
  · dsimp only [G]; omega
  · exact hI
  · dsimp only [prod, cancels, initMem, H] at hpaired4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hcombined9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
  · exact hoverlap
  · exact htwo
  · exact hP
  · dsimp only [prod, initMem, H] at hcreate4 hrecs_32 ⊢
    rcases hcreate4 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · dsimp only [prod, initMem, H, r₉] at hcreate9 hrecs_32 hbudget9 ⊢
    rcases hcreate9 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Matmul4x4.LowerBound
'''
p.write_text(s)
