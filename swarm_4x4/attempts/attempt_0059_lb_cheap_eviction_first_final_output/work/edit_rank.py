from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/ResidentCut.lean')
s=p.read_text().replace('rw [hs] at hpre ⊢\n      exact ih hpre','rw [hs] at hpre\n      exact ih hpre')
s=s.replace('    {qs : List QuadForm} {gs : List LinVec} (hq : qs.length ≤ 3) (hg : gs.length ≤ 7)\n    (hm', '    {qs : List QuadForm} {gs : List LinVec} {dim : Nat} (hmin : 2 ≤ dim)\n    (hq : qs.length ≤ 3) (hg : gs.length ≤ dim)\n    (hm',1)
s=s.replace("gs'.length ≤ 7", "gs'.length ≤ dim",1)
s=s.replace('(by rw [other_len ⟨hd1,hd4⟩]; omega) (by simp)','(by rw [other_len ⟨hd1,hd4⟩]; omega) (by simpa using hmin)',1)
s=s.replace('cheap_mixed ops hr hd hzero hq hg hm','cheap_mixed ops hr hd hzero (by decide) hq hg hm')
i=s.index('/-- With four cheap exits, the unique')
s=s[:i]+'''private theorem unique_read_source {m : Mem} {srcs : List Nat}
    (h : readPredCount isQNonZero 4 m srcs = 1) :
    ∃ a v, a ∈ srcs ∧ 4 < a ∧ memGet m a = some v ∧ isQNonZero v ∧
      ∀ b w, b ∈ srcs → 4 < b → memGet m b = some w → isQNonZero w → w = v := by
  induction srcs with
  | nil => simp [readPredCount, sumList] at h
  | cons a srcs ih =>
    simp only [readPredCount, sumList_cons] at h
    cases ha : memGet m a with
    | none =>
      simp only [ha, Nat.zero_add] at h
      obtain ⟨b,w,hb,hb4,hw,hwq,hu⟩ := ih h
      refine ⟨b,w,List.mem_cons_of_mem _ hb,hb4,hw,hwq,?_⟩
      intro j v hj hj4 hv hvq
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ha] at hv
        contradiction
      · exact hu j v hj hj4 hv hvq
    | some v =>
      by_cases ht : 4 < a ∧ isQNonZero v
      · simp [ha, ht, b2n] at h
        have hz : readPredCount isQNonZero 4 m srcs = 0 := by
          unfold readPredCount
          omega
        refine ⟨a,v,by simp,ht.1,ha,ht.2,?_⟩
        intro b w hb hb4 hw hwq
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Option.some.inj (hw.symm.trans ha)
        · rcases q_of_read hb hw hz with hb4' | hwz
          · omega
          · contradiction
      · simp [ha, ht, b2n] at h
        obtain ⟨b,w,hb,hb4,hw,hwq,hu⟩ := ih h
        refine ⟨b,w,List.mem_cons_of_mem _ hb,hb4,hw,hwq,?_⟩
        intro j u hj hj4 hget huq
        rcases List.mem_cons.mp hj with rfl | hj
        · have heq := Option.some.inj (ha.symm.trans hget)
          exact False.elim (ht ⟨hj4, heq ▸ huq⟩)
        · exact hu j u hj hj4 hget huq

'''+s[i:]
s=s.replace('      ∀ d, 1 ≤ d → d ≤ 4 → ¬ ImDimLe (qOfPoly ((memGet after d).getD [])) 7 := by','''      (∀ d, 1 ≤ d → d ≤ 4 → ¬ ImDimLe (qOfPoly ((memGet after d).getD [])) 7) ∧
      ∃ a v, a ∈ instSrcs reader ∧ 4 < a ∧ memGet before a = some v ∧
        ¬ ImDimLe (qOfPoly v) 5 := by''',1)
s=s.replace('    refine ⟨after,ac,rfl,?_,?_⟩\n    · apply Classical.byContradiction','''    have hbefore : cheapWriteReads init pre = 0 := by
      have h := cheapWriteReads_le init pre
      change traceCount isQNonZero 4 init pre = 0 at hpre0
      omega
    have hdst : instDst reader ≤ 4 := by
      apply Classical.byContradiction''',1)
s=s.replace('      have hbefore : cheapWriteReads init pre = 0 := by\n        have h := cheapWriteReads_le init pre\n        change traceCount isQNonZero 4 init pre = 0 at hpre0\n        omega\n','',1)
s=s.replace('    · intro d hd1 hd4 hsmall\n      exact cheap_full_after_import p hrest hc he\n        (stepInst_preserves_validDeg (runOps_preserves_validDeg pre hpre hinit) hs)\n        htail hd1 hd4 hsmall','''    have hdBefore := runOps_preserves_validDeg pre hpre hinit
    have hdAfter := stepInst_preserves_validDeg hdBefore hs
    have hfull : ∀ d, 1 ≤ d → d ≤ 4 →
        ¬ ImDimLe (qOfPoly ((memGet after d).getD [])) 7 :=
      fun _ hd1 hd4 hsml => cheap_full_after_import p hrest hc he hdAfter htail hd1 hd4 hsml
    refine ⟨after,ac,rfl,hdst,hfull,?_⟩
    obtain ⟨a,v,ha,ha4,hv,_,huniq⟩ := unique_read_source hread
    refine ⟨a,v,ha,ha4,hv,?_⟩
    intro hsmall
    obtain ⟨vs,hlen,hspan⟩ := hsmall
    have hinitMixed : ∀ a v, 1 ≤ a → a ≤ 4 → memGet init a = some v →
        Mixed [] [] (qOfPoly v) := by
      intro b w _ _ hw
      rw [(initMem_validDeg_and_qZero p.inputs b w hw).2]
      exact mixed_zero _ _
    obtain ⟨qs, gs, hq, hgs, hcheap⟩ := cheap_mixed pre hpre hinit hbefore
      (dim := 2) (Nat.le_refl 2) (by simp) (by simp) hinitMixed
    have liftLeft : ∀ q, Mixed qs gs q → Mixed qs (gs ++ vs) q := by
      intro q ⟨r,hr,hqr⟩
      exact ⟨r,hr,imInSpan_mono (fun _ h => List.mem_append_left _ h) hqr⟩
    have hvMixed : Mixed qs (gs ++ vs) (qOfPoly v) := by
      refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
      rw [qadd_zero]
      exact imInSpan_mono (fun _ h => List.mem_append_right _ h) hspan
    have hn : isMulInst reader = false := by
      cases reader with
      | copy | add | sub => rfl
      | mul d s t =>
        obtain ⟨u,w,x,hu,hw,hp,rfl⟩ := stepInst_mul_inv hs
        have hd := (stepInst_srcs_pos hs).1
        apply False.elim (hfull d hd hdst _)
        simp only [memGet_memSet_eq, Option.getD_some]
        rw [(polyMulChecked_props (hdBefore _ _ hu) (hdBefore _ _ hw) hp).2.2.1]
        exact imDimLe_mono (by decide) (imDimLe_wedge _ _)
    apply four_cheap_requires_import p hrest hc he hdAfter htail hq
      (show (gs ++ vs).length ≤ 7 by simp only [List.length_append]; omega)
    intro b w hb1 hb4 hw
    by_cases hb : b = instDst reader
    · subst b
      apply mixed_of_step hs _ hn hw
      intro j u hj hu
      by_cases hj4 : j ≤ 4
      · exact liftLeft _ (hcheap j u ((stepInst_srcs_pos hs).2 j hj).1 hj4 hu)
      · by_cases hqu : isQNonZero u
        · rw [huniq j u hj (by omega) hu hqu]
          exact hvMixed
        · have hqu' : qOfPoly u = qZero := Classical.byContradiction hqu
          rw [hqu']
          exact mixed_zero _ _
    · rw [stepInst_other_eq hs hb] at hw
      exact liftLeft _ (hcheap b w hb1 hb4 hw)''',1)
p.write_text(s)
