from pathlib import Path

path = Path('candidate/lean/Matmul4x4/Proofs/SlicedFinalCuts.lean')
s = path.read_text()
start = s.index('private theorem mixedOfImage')
end = s.index('private def isMul', start)
s = s[:start] + '''private def Tracked (qs : List QuadForm) (gs : List LinVec) (q r : QuadForm) :=
  InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem trackedFresh {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : ImInSpan gs q) : Tracked qs gs q qZero := by
  refine ⟨inSpan_zero quadXorMod _, ?_⟩
  have hz : qAdd q qZero = q := by funext i j; exact bxor_false (q i j)
  exact hz.symm ▸ h

private theorem trackedEntry {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : InSpan quadXorMod qs q) : Tracked qs gs q q := by
  refine ⟨h, ?_⟩
  have hz : qAdd q q = qZero := by funext i j; exact bxor_self (q i j)
  rw [hz]
  intro i
  exact inSpan_zero linXorMod _

private theorem trackedAdd {qs : List QuadForm} {gs : List LinVec} {u v r s : QuadForm}
    (hu : Tracked qs gs u r) (hv : Tracked qs gs v s) :
    Tracked qs gs (qAdd u v) (qAdd r s) := by
  refine ⟨inSpan_add quadXorMod _ hu.1 hv.1, ?_⟩
  have he : qAdd (qAdd u v) (qAdd r s) = qAdd (qAdd u r) (qAdd v s) := by
    funext i j
    simp only [qAdd]
    cases u i j <;> cases v i j <;> cases r i j <;> cases s i j <;> rfl
  rw [he]
  exact imInSpan_qAdd hu.2 hv.2

private def carryStep (g : Nat → QuadForm) : Inst → Nat → QuadForm
  | .copy d x => fun a => if a = d then g x else g a
  | .add d x y | .sub d x y => fun a => if a = d then qAdd (g x) (g y) else g a
  | .mul d _ _ => fun a => if a = d then qZero else g a

private theorem carryStep_other (g : Nat → QuadForm) (i : Inst) {a : Nat}
    (h : a ≠ instDst i) : carryStep g i a = g a := by
  cases i <;> simpa [carryStep, instDst] using h

private def carryRun (g : Nat → QuadForm) : List Inst → Nat → QuadForm
  | [] => g
  | i :: tail => carryRun (carryStep g i) tail

private def entryForm (m : Mem) (a : Nat) : QuadForm :=
  match memGet m a with
  | some v => qOfPoly v
  | none => qZero

''' + s[end:]
s = s.replace('''    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hl :''','''    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (g : Nat → QuadForm)
    (hl :''',1)
s = s.replace('''      Mixed qs gs (qOfPoly v)) :
    (∀ a v, a ∈ ls → memGet f a = some v → InSpan linXorMod gs (lOfPoly v)) ∧
    (∀ a v, a ∈ rq → memGet f a = some v → Mixed qs gs (qOfPoly v)) := by
  induction ops generalizing m c with''','''      Tracked qs gs (qOfPoly v) (g a)) :
    (∀ a v, a ∈ ls → memGet f a = some v → InSpan linXorMod gs (lOfPoly v)) ∧
    (∀ a v, a ∈ rq → memGet f a = some v →
      Tracked qs gs (qOfPoly v) (carryRun g ops a)) := by
  induction ops generalizing m c g with''',1)
s = s.replace('''      apply ih hr (stepInst_preserves_validDeg hd hs)''','''      change _ ∧ (∀ a v, a ∈ rq → memGet f a = some v →
        Tracked qs gs (qOfPoly v) (carryRun (carryStep g i) tail a))
      apply ih hr (stepInst_preserves_validDeg hd hs) (carryStep g i)''',1)
s = s.replace('''            exact readQ ⟨ha,rfl⟩ src w (by simp [instSrcs]) hw''','''            simpa [carryStep] using readQ ⟨ha,rfl⟩ src w (by simp [instSrcs]) hw''',1)
s = s.replace('''            rw [qOfPoly_polyAdd]
            exact mixedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)''','''            simp only [qOfPoly_polyAdd, carryStep, if_pos rfl]
            exact trackedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)''',1)
s = s.replace('''            rw [qOfPoly_polySub]
            exact mixedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)''','''            simp only [qOfPoly_polySub, carryStep, if_pos rfl]
            exact trackedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)''',1)
s = s.replace('''            rw [hqw]
            apply mixedOfImage''','''            simp only [hqw, carryStep, if_pos rfl]
            apply trackedFresh''',1)
s = s.replace('''        · exact hq a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)''','''        · rw [carryStep_other g i hw]
          exact hq a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)''',1)
s = s.replace('''theorem interval_span (select : Fin 16 → Bool)''','''private theorem interval_tracked (select : Fin 16 → Bool)''',1)
s = s.replace('''      Mixed (entryQuads select p m ops suffix) (entryLinears select p m ops suffix) (cOutIdx idx) := by''','''      Tracked (entryQuads select p m ops suffix) (entryLinears select p m ops suffix) (cOutIdx idx)
        (carryRun (entryForm m) ops (nthDef 0 p.outputs idx.val)) := by''',1)
s = s.replace('''    [] (targetAddresses select p ops suffix) ops hr hd
''','''    [] (targetAddresses select p ops suffix) ops hr hd (entryForm m)
''',1)
s = s.replace('''      by_cases hz : qOfPoly v = qZero
      · rw [hz]; exact mixedOfImage (fun _ => inSpan_zero linXorMod _)
      · have haddr : a ∈ (addresses select p ops suffix).2 := (mem_distinct _).mpr ha
        have hmem := mem_myFilterMap_of _ haddr hm
        exact mixedOfEntry (List.mem_filter.mpr
          ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩))''','''      have he : entryForm m a = qOfPoly v := by simp [entryForm, hm]
      rw [he]
      apply trackedEntry
      by_cases hz : qOfPoly v = qZero
      · rw [hz]; exact inSpan_zero quadXorMod _
      · have haddr : a ∈ (addresses select p ops suffix).2 := (mem_distinct _).mpr ha
        have hmem := mem_myFilterMap_of _ haddr hm
        exact inSpan_mem quadXorMod _ (List.mem_filter.mpr
          ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩))''',1)
needle = '''private noncomputable def qualifies'''
index = s.index(needle)
s = s[:index] + '''theorem interval_span (select : Fin 16 → Bool) {p : Program} {m n f : Mem} {c d cf : Nat}
    (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∀ idx ∈ targets select p ops suffix,
      Mixed (entryQuads select p m ops suffix) (entryLinears select p m ops suffix) (cOutIdx idx) := by
  intro idx hi
  have h := interval_tracked select ops suffix hr ht hd hc idx hi
  exact ⟨_, h.1, h.2⟩

/-- Subtract the portion propagated from the start of the interval through
    copies, additions and subtractions. A multiplication resets this portion. -/
def residualQuad (p : Program) (m : Mem) (ops : List Inst) (idx : Fin 16) : QuadForm :=
  qAdd (cOutIdx idx) (carryRun (entryForm m) ops (nthDef 0 p.outputs idx.val))

''' + s[index:]
# Exact residual contraction supersedes the common kernel. Its rows already lie in the required span.
start = s.index('private theorem contract_zero')
end = s.index('private theorem contract_inSpan',start)
s = s[:start] + s[end:]
start = s.index('private theorem witness_span')
end = s.index('private noncomputable def pooledAddresses',start)
s = s[:start] + s[end:]
s = s.replace('''  (∀ w ∈ ws, ∀ q ∈ entryQuads (singleton w.1) p m ops suffix, contractRows q w.2 = vZero) ∧
''','')
s = s.replace('contractRows (cOutIdx w.1) w.2','contractRows (residualQuad p m ops w.1) w.2')
s = s.replace('⟨hfinal, hquad, hzero, hadd, hfree, hpiv⟩','⟨hfinal, hzero, hadd, hfree, hpiv⟩')
s = s.replace('''    have hs := interval_span (singleton w.1) ops suffix hr ht hd hc _ (hfinal w hw)
    have hl := witness_span w.2 hs (hquad w hw)''','''    have hs := interval_tracked (singleton w.1) ops suffix hr ht hd hc _ (hfinal w hw)
    have hl := contract_inSpan hs.2 w.2''')
path.write_text(s)
