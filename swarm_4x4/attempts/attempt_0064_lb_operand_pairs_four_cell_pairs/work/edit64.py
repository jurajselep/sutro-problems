from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/CopyCharge.lean')
s=p.read_text()
idx=s.index('private theorem pair_scan')
s=s[:idx]+'''/-- Direction entries emitted by the four-cell cover, in instruction order.
    The operands of a product are taken from the memory before its write. -/
noncomputable def pairedEvents (S : Nat) (m : Mem) (out : List Nat) : List Inst → List LinVec
  | [] => []
  | i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) =>
      let emit (d : Nat) (v : Poly) :=
        if isQZero v ∧ lOfPoly v ≠ vZero then recordCheap S d v [] else []
      let extra :=
        match i with
        | .copy d a =>
          if S < a then (memGet m a).elim [] (emit d) else []
        | .add d _ _ | .sub d _ _ => (memGet next d).elim [] (emit d)
        | .mul d a b =>
          match memGet m a, memGet m b, memGet next d with
          | some v, some w, some z =>
            if d ∈ qLiveExactBefore next rest out ∧ qOfPoly z ≠ qZero then
              outside S a v ++ outside S b w else []
          | _, _, _ => []
      extra ++ pairedEvents S next out rest

private theorem recordCheap_append (S d : Nat) (v : Poly) (ks : List LinVec) :
    recordCheap S d v [] ++ ks = recordCheap S d v ks := by
  unfold recordCheap
  split <;> rfl

'''+s[idx:]
start=s.index('private theorem pair_scan')
t=s[start:]
t=t.replace('∃ cc : List LinVec, cheap ⊆ cc ∧','∃ cc : List LinVec, cc.Perm (pairedEvents S m out ops ++ cheap) ∧ cheap ⊆ cc ∧',1)
t=t.replace('⟨cheap, fun _ h => h,','⟨cheap, List.Perm.refl _, fun _ h => h,',1)
t=t.replace('⟨cc, hsub, hmem, hcost⟩','⟨cc, hperm, hsub, hmem, hcost⟩').replace('⟨cc, hcsub, hmem, hcost⟩','⟨cc, hperm, hcsub, hmem, hcost⟩').replace('⟨cc,hnext,hmem,hcost⟩','⟨cc,hperm,hnext,hmem,hcost⟩')
t=t.replace('exact ⟨cc, (recordCheap_subset','refine ⟨cc, ?_, (recordCheap_subset',1)
t=t.replace('hmem, by omega⟩\n        · have hc\'','''hmem, by omega⟩
          simp only [pairedEvents, hs0, hz.1, if_true, hm, Option.elim_some, hz.2, and_self]
          rw [List.append_assoc]
          rw [← recordCheap_append S d v cheap] at hperm
          exact hperm.trans (List.perm_append_comm.append_right cheap)
        · have hc\'''',1)
t=t.replace('exact ⟨cc, hsub, hmem, by omega⟩\n      | mul','''refine ⟨cc, ?_, hsub, hmem, by omega⟩
          by_cases he : S < s
          · have hh : ¬ (isQZero v ∧ lOfPoly v ≠ vZero) := fun h => hz ⟨he,h⟩
            simpa [pairedEvents, hs0, he, hm, hh] using hperm
          · simpa [pairedEvents, hs0, he] using hperm
      | mul''',1)
t=t.replace('refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_⟩','''refine ⟨extra ++ cc, ?_, hcsub.trans hold, ?_, ?_⟩
          · simpa [pairedEvents, hs0, hm1, hm2, memGet_memSet_eq, of_decide_eq_true he,
              extra, List.append_assoc] using hperm.append_left extra''',1)
t=t.replace('· exact ⟨cc, hcsub, hmem, by omega⟩','''· rename_i he
          have hh := of_decide_eq_false he
          refine ⟨cc, ?_, hcsub, hmem, by omega⟩
          simpa [pairedEvents, hs0, hm1, hm2, memGet_memSet_eq, hh] using hperm''',1)
# Make pair_arrival give its exactly recorded next list.
t=t.replace('obtain ⟨next,hsub,hknown,hlen⟩','obtain ⟨next,hshape,hsub,hknown,hlen⟩')
t=t.replace('refine ⟨cc, hsub.trans hnext, hmem, ?_⟩\n        dsimp only [z] at hcost hlen\n        omega','''refine ⟨cc, ?_, hsub.trans hnext, hmem, ?_⟩
        · rw [hshape] at hperm
          by_cases h : isQZero z ∧ lOfPoly z ≠ vZero
          · rw [if_pos h, ← recordCheap_append] at hperm
            have hp := hperm.trans (List.perm_append_comm.append_right cheap)
            dsimp only [z] at h hp
            simpa [pairedEvents, hs0, memGet_memSet_eq, h, List.append_assoc] using hp
          · rw [if_neg h] at hperm
            dsimp only [z] at h
            simpa [pairedEvents, hs0, memGet_memSet_eq, h] using hperm
        · dsimp only [z] at hcost hlen
          omega''',1)
t=t.replace('obtain ⟨cc, _, hmem, hcost⟩','obtain ⟨cc, _, _, hmem, hcost⟩',1)
s=s[:start]+t
s=s.replace('∃ next : List LinVec,\n','∃ next : List LinVec,\n',1)
s=s.replace('∃ next : List LinVec, cheap ⊆ next ∧','∃ next : List LinVec, next = (if isQZero z ∧ lOfPoly z ≠ vZero then recordCheap S d z cheap else cheap) ∧ cheap ⊆ next ∧',1)
s=s.replace('⟨recordCheap S d z cheap, recordCheap_subset','⟨recordCheap S d z cheap, by rw [if_pos hz], recordCheap_subset',1)
s=s.replace('⟨cheap, fun _ h => h, write hk','⟨cheap, by rw [if_neg hz], fun _ h => h, write hk',1)
p.write_text(s)
