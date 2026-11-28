private theorem entry_write {S d : Nat} {m : Mem} {v : Poly} {x : LinVec}
    (before : ¬ cheapPresent S m x) (after : cheapPresent S (memSet m d v) x) :
    (0 < d ∧ d ≤ S) ∧ isQZero v ∧ lOfPoly v ≠ vZero ∧ lOfPoly v = x := by
  obtain ⟨hx,a,w,ha,hs,hm,hq,he⟩ := after
  by_cases e : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact ⟨⟨ha,hs⟩,hq,he ▸ hx,he⟩
  · exact False.elim (before ⟨hx,a,w,ha,hs,by simpa [memGet_memSet_ne _ _ e] using hm,hq,he⟩)

/-- Every actual re-entry records a token at its restoring write. -/
private theorem entry_token {S : Nat} {out : List Nat} {rest : List Inst} {i : Inst}
    {m next : Mem} {cost : Nat} {x : LinVec}
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m 0 i = some (next,cost))
    (before : ¬ cheapPresent S m x) (after : cheapPresent S next x) :
    x ∈ stepTokens S out rest m next i := by
  cases i with
  | copy d a =>
    have ha := (stepInst_srcs_pos hs).2 a (by simp [instSrcs])
    obtain ⟨v,hm,rfl⟩ := stepInst_copy_inv hs
    obtain ⟨hd,hq,hn,he⟩ := entry_write before after
    have high : S < a := by
      by_contra h
      exact before ⟨he ▸ hn,a,v,ha.1,by omega,hm,hq,he⟩
    simp [stepTokens, hm, high, hq, hn, recordCheap, hd, he]
  | mul d a b =>
    obtain ⟨v,w,z,hv,hw,hp,rfl⟩ := stepInst_mul_inv hs
    have hz := (polyMulChecked_props (hdeg _ _ hv) (hdeg _ _ hw) hp).2.1
    exact False.elim ((entry_write before after).2.2.1 hz)
  | add d a b | sub d a b =>
    obtain ⟨v,w,hv,hw,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
    obtain ⟨hd,hq,hn,he⟩ := entry_write before after
    simp [stepTokens, memGet_memSet_eq, hq, hn, recordCheap, hd, he]

/-- An exact product read while the direction is absent contributes a token
at its actual source slot. -/
private theorem absent_exact_token {S a b d : Nat} {out : List Nat} {rest : List Inst}
    {m next : Mem} {v w z : Poly} {x : LinVec}
    (absent : ¬cheapPresent S m x) (nonzero : x ≠ vZero) (ha : 0 < a)
    (hv : memGet m a = some v) (hw : memGet m b = some w)
    (hz : memGet next d = some z) (hl : lOfPoly v = x) (hq : isQZero v)
    (exactProduct : d ∈ qLiveExactBefore next rest out ∧ qOfPoly z ≠ qZero) :
    x ∈ stepTokens S out rest m next (.mul d a b) := by
  have high : S < a := by
    by_contra h
    exact absent ⟨nonzero,a,v,ha,by omega,hv,hq,hl⟩
  simp [stepTokens, hv, hw, hz, exactProduct, outside, high, hl]

