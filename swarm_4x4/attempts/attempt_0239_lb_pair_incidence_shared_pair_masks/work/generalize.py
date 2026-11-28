from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/PhysicalMajorCuts.lean')
s=p.read_text()
a=s.index('/-- Extends the four-major')
b=s.index('  classical\n  let m := actualMajor',a)
s=s[:a]+'''/-- A ten-character cut disjoint from the major support charges excess leaf
visibility to the same near characters that supplied the rank demand. -/
theorem ten_cut_failure_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (q : Nat) (qsize : pop q=10)
    (qpos : ∀ f : F, q.testBit f.val=true → 0<f.val)
    (noMajor : ∀ f : F, q.testBit f.val=true → has (actualMajor rs ks) f=false)
    (leafCap : ∀ t l : F, pop (q &&& seen t) ≤ 4 + MajorLeafFailureWeights.cutFailures q t l)
    (pairCap : ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) :
    let U := ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
    320 + U ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks +
      sumList (misses rs ks) ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))) := by
'''+s[b:]
s=s.replace('  let q := weighted (MajorLeafCatalogue.tags m)\n','',1)
a=s.index('  have size : MajorLeafCatalogue.size m=4')
b=s.index('  have qlen',a)
s=s[:a]+s[b:]
s=s.replace('have pos := weighted_nonzero _ f qf','have pos := qpos f qf',1)
a=s.index('/-- The near-character component')
b=s.index('  let nearCut',a)
s=s[:a]+'''/-- Sum the physical near-character component capacities over the cut. -/
theorem ten_cut_near_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (q : Nat) (qsize : pop q=10)
    (qpos : ∀ f : F, q.testBit f.val=true → 0<f.val)
    (noMajor : ∀ f : F, q.testBit f.val=true → has (actualMajor rs ks) f=false)
    (leafCap : ∀ t l : F, pop (q &&& seen t) ≤ 4 + MajorLeafFailureWeights.cutFailures q t l)
    (pairCap : ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) :
    let U := ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
    320 ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks + (1+ContractedEndpointBudget.B rs ks)*U := by
'''+s[b:]
s=s.replace('have cut := weighted_failure_budget rs ks nd he hk used four span',
'''have cut := ten_cut_failure_budget rs ks nd he hk used q qsize qpos noMajor leafCap pairCap''')
s=s.replace('have pos := weighted_nonzero _ f (List.mem_filter.mp hc).2','have pos := qpos f (List.mem_filter.mp hc).2')
i=s.index('end Matmul4x4.Proofs.PhysicalMajorCuts')
s=s[:i]+'''theorem weighted_near_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (four : (AllLeafFailures.high rs ks).length=4)
    (span : ¬ MajorLeafCuts.Annihilator (actualMajor rs ks)) :
    let q := weighted (MajorLeafCatalogue.tags (actualMajor rs ks))
    let U := ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
    320 ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks + (1+ContractedEndpointBudget.B rs ks)*U := by
  let m := actualMajor rs ks
  have size : MajorLeafCatalogue.size m=4 := (actual_size rs ks).trans four
  obtain ⟨noMajor,leafCap⟩ := MajorLeafFailureWeights.leaf_failure_charge m (actual_zero rs ks) size span
  obtain dead|⟨_,qsize,_,pairCap⟩ := MajorLeafCuts.four_cut m (actual_zero rs ks) size
  · exact (span dead).elim
  · exact ten_cut_near_budget rs ks nd he hk used _ qsize (weighted_nonzero _) noMajor leafCap pairCap

'''+s[i:]
p.write_text(s)
