from pathlib import Path
path = Path('candidate/lean/Matmul4x4/Proofs/ResidentCut.lean')
src = path.read_text()
base = src[src.index('private theorem cheap_mixed ('):src.index('private theorem cheap_mixed_at')]
base = base.replace('cheap_mixed (','cheap_mixed_low_imports (')
base = base.replace('(hcost : cheapWriteReads m ops = 0)', '(hhigh : traceCount isHighQ 4 m ops = 0)')
base = base.replace('(hg : gs.length ≤ dim)', '(hg : gs.length + 2 * traceCount isQNonZero 4 m ops ≤ dim)')
base = base.replace('⟨qs, gs, hq, hg, hr.1 ▸ hm⟩','⟨qs, gs, hq, by simpa [traceCount] using hg, hr.1 ▸ hm⟩')
base = base.replace('simp only [cheapWriteReads, hs0] at hcost\n      have htail : cheapWriteReads m\' ops = 0 := by omega', '''simp only [traceCount, hs0] at hhigh hg
      have htail : traceCount isHighQ 4 m' ops = 0 := by omega
      have hhead : readPredCount isHighQ 4 m (instSrcs i) = 0 := by omega''')
base = base.replace('(by rw [other_len ⟨hd1,hd4⟩]; omega) (by simpa using hmin)', '''(by rw [other_len ⟨hd1,hd4⟩]; omega)
            (by simp only [List.length_cons, List.length_nil]; omega)''')
base = base.replace('· apply ih hr hd\' htail hq hg\n', '''· obtain ⟨extra, hextra, hspan⟩ := small_read_span m (instSrcs i) hhead
        apply ih hr hd' htail (gs := gs ++ extra) hq
          (by rw [List.length_append]; omega)
''')
start = base.index('          have hhead : readPredCount isQNonZero')
end = base.index('        · rw [stepInst_other_eq hs he] at hv',start)
base = base[:start] + '''          intro s w hmem hw
          by_cases h4 : s ≤ 4
          · exact mixed_mono (hm s w ((stepInst_srcs_pos hs).2 s hmem).1 h4 hw)
              (fun _ h => List.mem_append_left _ h)
          · refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
            rw [qadd_zero]
            exact imInSpan_mono (fun _ h => List.mem_append_right _ h)
              (hspan s w hmem (by omega) hw)
''' + base[end:]
base = base.replace('exact hm a v ha1 ha4 hv', '''exact mixed_mono (hm a v ha1 ha4 hv) (fun _ h => List.mem_append_left _ h)''')
helpers = '''private theorem mixed_mono {qs : List QuadForm} {gs gs' : List LinVec} {q : QuadForm}
    (h : Mixed qs gs q) (hsub : gs ⊆ gs') : Mixed qs gs' q := by
  obtain ⟨r, hr, hspan⟩ := h
  exact ⟨r, hr, imInSpan_mono hsub hspan⟩

private theorem small_read_span (m : Mem) (srcs : List Nat)
    (h : readPredCount isHighQ 4 m srcs = 0) :
    ∃ gs : List LinVec, gs.length ≤ 2 * readPredCount isQNonZero 4 m srcs ∧
      ∀ a v, a ∈ srcs → 4 < a → memGet m a = some v → ImInSpan gs (qOfPoly v) := by
  induction srcs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a srcs ih =>
    simp only [readPredCount, sumList_cons] at h
    have ht : readPredCount isHighQ 4 m srcs = 0 := by unfold readPredCount; omega
    obtain ⟨gs, hgs, hspan⟩ := ih ht
    by_cases ha : 4 < a
    · cases hv : memGet m a with
      | none =>
        refine ⟨gs, ?_, ?_⟩
        · simpa [readPredCount, hv] using hgs
        · intro b v hb h4 hw
          rcases List.mem_cons.mp hb with rfl | hb
          · simp [hv] at hw
          · exact hspan b v hb h4 hw
      | some v =>
        by_cases hq : qOfPoly v = qZero
        · refine ⟨gs, ?_, ?_⟩
          · simpa [readPredCount, hv, isQNonZero, hq, b2n] using hgs
          · intro b w hb h4 hw
            rcases List.mem_cons.mp hb with rfl | hb
            · rw [hv] at hw
              obtain rfl := Option.some.inj hw
              rw [hq]
              intro j
              exact inSpan_zero linXorMod _
            · exact hspan b w hb h4 hw
        · have hsmall : ImDimLe (qOfPoly v) 2 := by
            apply Classical.byContradiction
            intro hn
            simp [hv, ha, show isHighQ v from hn, b2n] at h
          obtain ⟨extra, hextra, hnew⟩ := hsmall
          refine ⟨extra ++ gs, ?_, ?_⟩
          · simp only [List.length_append, readPredCount, sumList_cons, hv,
              b2n_decide_pos (show 4 < a ∧ isQNonZero v from ⟨ha,hq⟩)]
            unfold readPredCount at hgs
            omega
          · intro b w hb h4 hw
            rcases List.mem_cons.mp hb with rfl | hb
            · rw [hv] at hw
              obtain rfl := Option.some.inj hw
              exact imInSpan_mono (fun _ h => List.mem_append_left _ h) hnew
            · exact imInSpan_mono (fun _ h => List.mem_append_right _ h) (hspan b w hb h4 hw)
    · refine ⟨gs, ?_, ?_⟩
      · unfold readPredCount at hgs ⊢
        simp only [sumList_cons]
        omega
      · intro b v hb h4 hw
        rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim (ha h4)
        · exact hspan b v hb h4 hw

'''
idx = src.index('private theorem cheap_mixed_at')
src = src[:idx] + helpers + base + src[idx:]
# Use the existing terminal dimension obstruction with an empty suffix.
idx = src.index('/-- In the absence of a further import')
thm = '''/-- Two rank-at-most-two expensive imports cannot supply all four cheap outputs.
After the last cheap multiplication, at most three arbitrary forms remain and
the exceptional support has dimension at most two plus two per import. -/
theorem two_imports_require_high (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    1 ≤ traceCount isHighQ 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  by_contra! hn
  have hz : traceCount isHighQ 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  obtain ⟨qs,gs,hqs,hgs,hm⟩ := cheap_mixed_low_imports p.ops hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) hz
    (qs := []) (gs := []) (dim := 6) (by decide) (by simp)
    (by simp only [List.length_nil]; omega)
    (fun a v _ _ h => by
      rw [(initMem_validDeg_and_qZero p.inputs a v h).2]
      exact mixed_zero _ _)
  exact four_cheap_requires_import p (ops := []) (by rfl) hc he
    (runOps_preserves_validDeg p.ops hr
      (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1))
    (by rfl) hqs (by omega) hm

'''
src = src[:idx] + thm + src[idx:]
path.write_text(src)
