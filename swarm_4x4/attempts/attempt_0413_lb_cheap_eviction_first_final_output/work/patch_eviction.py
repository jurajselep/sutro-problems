from pathlib import Path

file = Path("candidate/lean/Matmul4x4/Proofs/EvictionCharge.lean")
text = file.read_text()
point = text.index("/-- The critical product")
text = text[:point] + """noncomputable def quadResident (m : Mem) (a : Nat) : Bool :=
  Classical.decide (qOfPoly ((memGet m a).getD []) ≠ qZero)

private def upperPart (v : Nat → Bool) (j : Nat) : Bool :=
  if 32 ≤ j then v j else false

private theorem comb_upper (gs : List (Nat → Bool)) (mask : Nat) :
    comb portSpace (gs.map upperPart) mask = upperPart (comb portSpace gs mask) := by
  induction gs generalizing mask with
  | nil => funext j; simp [comb, upperPart, portSpace]
  | cons g gs ih =>
    simp only [List.map_cons, comb, ih]
    split
    · funext j
      by_cases h : 32 ≤ j <;> simp [upperPart, portSpace, h]
    · rfl

private theorem qzero_upper (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (v : Poly) (hq : qOfPoly v = qZero) :
    upperPart (rankLossProjection dual coord v) = portSpace.zero := by
  funext j
  by_cases h : j < 32
  · simp [upperPart, portSpace, show ¬ 32 ≤ j by omega]
  · by_cases hk : j - 32 < 4
    · simp [upperPart, rankLossProjection, portSpace, Nat.le_of_not_gt h, h, hk, hq, iota, qZero, vZero, hz]
    · simp [upperPart, rankLossProjection, portSpace, h, hk]

private theorem quadratic_slots (gs small : List (Nat → Bool))
    (gspan : ∀ g ∈ gs, InSpan portSpace small (upperPart g))
    (wspan : ∀ w ∈ witnesses, InSpan portSpace gs w) : 4 ≤ small.length := by
  let unit := fun (i : Nat) (j : Nat) => (32 + i) == j
  let upper := [unit 0, unit 1, unit 2, unit 3]
  have hup : ∀ i : Nat, i < 4 → unit i ∈ witnesses := by
    intro i h
    exact List.mem_map.mpr ⟨⟨32+i, by omega⟩, mem_finList _, rfl⟩
  have hw : ∀ u ∈ upper, InSpan portSpace small u := by
    intro u hu
    simp only [upper, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨i, hi, rfl⟩ : ∃ i : Nat, i < 4 ∧ u = unit i := by
      rcases hu with h | h | h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
    have he : upperPart (unit i) = unit i := by
      funext j
      by_cases hj : 32 ≤ j
      · simp [upperPart, hj]
      · simp [upperPart, unit, hj, show 32 + i ≠ j by omega]
    obtain ⟨m, hm, hv⟩ := wspan _ (hup i hi)
    have spans := inSpan_mono portSpace (gs.map upperPart) (by
      intro g hg
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
      exact gspan _ hv) (v := upperPart (unit i))
    rw [← hv, ← comb_upper, ← List.length_map (f := upperPart)] at hm ⊢
    exact he ▸ spans ⟨m, hm, by rw [comb_upper, hv]; rfl⟩
  exact pivots_le_length portSpace small upper (fun j v => v (32+j))
    (fun _ => rfl) (fun _ _ _ => rfl) (by
      intro i j hi hj
      change i < 4 at hi
      change j < 4 at hj
      have di : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have dj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases di with rfl | rfl | rfl | rfl <;>
        rcases dj with rfl | rfl | rfl | rfl <;> decide) hw

""" + text[point:]
text = text.replace("""    36 ≤ (liveTau (i :: tail) p.outputs).length + (if needsSeed then 1 else 0) := by""", """    36 ≤ (liveTau (i :: tail) p.outputs).length + (if needsSeed then 1 else 0) ∧
    3 ≤ ((liveTau (i :: tail) p.outputs).filter (quadResident m)).length ∧
    ((liveTau (i :: tail) p.outputs).length = 35 → quadResident next (instDst i) = true) := by""")
start = text.index("  have hdim := pivots_le_length")
end = text.index("\nprivate theorem countGt_length", start)
text = text[:start] + """  have hw := witnesses_span p hcol dual coord row col hcols _ hfull gs hpure hfinal
  have dim := fun ws => pivots_le_length portSpace ws witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa [witnesses_len] using witnesses_pivot)
  have hdim := dim gs hw
  have width : 36 ≤ (liveTau (i :: tail) p.outputs).length + (if needsSeed then 1 else 0) := by
    simp only [witnesses_len, gs, cut, List.length_append, List.length_map] at hdim
    by_cases h : needsSeed <;> simpa [needsSeed, seeds, h] using hdim
  refine ⟨width, ?_, ?_⟩
  · let live := liveTau (i :: tail) p.outputs
    let small := ((live.filter (quadResident m)).map
      (fun a => upperPart (proj ((memGet m a).getD [])))) ++ [upperPart seed]
    have hsz := quadratic_slots gs small (by
      intro g hg
      rcases List.mem_append.mp hg with hc | hs
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
        by_cases hq : qOfPoly ((memGet m a).getD []) = qZero
        · rw [qzero_upper dual coord hz _ hq]
          exact inSpan_zero _ _
        · exact inSpan_mem _ _ (List.mem_append_left _ (List.mem_map.mpr
            ⟨a,List.mem_filter.mpr ⟨ha, by simp [quadResident, hq]⟩,rfl⟩))
      · have he : g = seed := by
          by_cases h : needsSeed <;> simpa [seeds, h] using hs
        exact inSpan_mem _ _ (List.mem_append_right _ (by simp [he]))) hw
    simp only [small, live, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hsz
    omega
  · intro hlen
    by_contra hq
    have hzero : qOfPoly ((memGet next (instDst i)).getD []) = qZero := by
      simpa [quadResident] using hq
    have hlin : lOfPoly ((memGet next (instDst i)).getD []) = vZero := by
      have hm : isMulInst i = true := by
        by_contra hm
        have hn : ¬ needsSeed := fun hh => hm hh.1
        simp [hn, hlen] at width
      cases i with
      | add | sub | copy => contradiction
      | mul d a b =>
        obtain ⟨v,w,r,hv,hw,hr,rfl⟩ := stepInst_mul_inv hs
        simpa [instDst, memGet_memSet_eq] using (polyMulChecked_props
          (hdeg _ _ hv) (hdeg _ _ hw) hr).2.1
    have se : seed = portSpace.zero := by
      funext j
      by_cases hj : j < 32
      · simp [seed, proj, rankLossProjection, hj, hlin, portSpace, vZero]
      · have he := congrFun (qzero_upper dual coord hz _ hzero) j
        simpa [upperPart, Nat.le_of_not_gt hj] using he
    have hd := dim cut (fun w hw' => inSpan_mono portSpace gs (by
      intro g hg
      rcases List.mem_append.mp hg with hc | hs
      · exact inSpan_mem _ _ hc
      · have he : g = seed := by
          by_cases h : needsSeed <;> simpa [seeds, h] using hs
        rw [he, se]
        exact inSpan_zero _ _) (hw w hw'))
    simp [cut, hlen, witnesses_len] at hd
""" + text[end:]
text = text.replace("have hwidth := critical_width p i tail hs ht hcol hdeg hfull hmiss",
                    "have hwidth := (critical_width p i tail hs ht hcol hdeg hfull hmiss).1")
file.write_text(text)
