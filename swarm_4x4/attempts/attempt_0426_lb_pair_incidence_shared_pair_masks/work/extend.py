from pathlib import Path
p = Path('candidate/lean/Matmul4x4/Proofs/TightNearPair.lean')
s = p.read_text().replace('import Matmul4x4.Proofs.PhysicalMajorCuts',
    'import Matmul4x4.Proofs.PhysicalFrontierCuts\nimport Matmul4x4.Proofs.TwoMajorCut')
p.write_text(s.replace('end Matmul4x4.Proofs.TightNearPair', '''/-- All near counts are impossible in the two-major slice of the same family. -/
theorem family_two_major_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (hh : (AllLeafFailures.high rs ks).length=2) : False := by
  let u := (AllLeafFailures.near rs ks).length
  let failures := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
  obtain ⟨total,freq,vis,upper,_,_⟩ := leaf_profile rs ks nd he hk used 2 c
  rw [p,d] at total
  rw [p,d,hh] at vis
  change failures ≤ (2+B rs ks)*u at upper
  change 480+2*2+u+2*B rs ks+2+8*Z rs ks ≤ 4*44+8*40 at vis
  have counts : B rs ks=4 ∨ (B rs ks=5 ∧ u=0) := by omega
  have b : B rs ks=4 := by
    rcases counts with four|⟨five,empty⟩
    · exact four
    · have basic := (PhysicalFrontierCuts.physical_cuts rs ks nd he hk used).1
      dsimp only at basic
      rw [←high_eq rs ks nd,←near_eq rs ks nd] at basic
      have low := basic hh
      change 224≤7*N rs ks+4*failures at low
      rw [empty,Nat.mul_zero] at upper
      omega
  have ⟨exactCount,shape⟩ := quad_shape rs ks used b c
  have nears : u=2 ∨ u≤1 := by omega
  rcases nears with two|few
  · exact impossible rs ks nd he hk used p d c hh two
  · have bound := TwoMajorCut.budget rs ks he hk used hh shape
    change 224≤6*N rs ks+C rs ks+4*failures at bound
    rw [exactCount] at bound
    rw [b] at upper
    omega

end Matmul4x4.Proofs.TightNearPair'''))
