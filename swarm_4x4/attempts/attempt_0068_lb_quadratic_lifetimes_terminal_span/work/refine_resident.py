from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/ResidentCut.lean')
s=p.read_text()
s=s.replace('private theorem q_of_read {m', 'private theorem span_of_read {base : List LinVec} {m',1)
s=s.replace('(h : readPredCount isQNonZero 4 m ss = 0) : a ≤ 4 ∨ qOfPoly v = qZero := by',
'''(h : readPredCount (fun w => ¬ ImInSpan base (qOfPoly w)) 4 m ss = 0) :
    a ≤ 4 ∨ ImInSpan base (qOfPoly v) := by''',1)
s=s.replace('show isQNonZero v from hn','hn',1)
s=s.replace('private theorem cheap_mixed (ops', 'private theorem cheap_mixed (base : List LinVec) (ops',1)
s=s.replace('(hcost : traceCount isQNonZero 4 m ops = 0)',
'''(hcost : traceCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4 m ops = 0)''',1)
start=s.index('private theorem cheap_mixed')
end=s.index('private theorem expected_quad',start)
blk=s[start:end]
blk=blk.replace('Mixed qs gs (qOfPoly v)', 'Mixed qs (base ++ gs) (qOfPoly v)')
blk=blk.replace("Mixed qs' gs' (qOfPoly v)", "Mixed qs' (base ++ gs') (qOfPoly v)")
blk=blk.replace('readPredCount isQNonZero 4','readPredCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4')
blk=blk.replace('traceCount isQNonZero 4','traceCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4')
blk=blk.replace('rcases q_of_read hmem hw hhead with h4 | hz','rcases span_of_read hmem hw hhead with h4 | hbase')
blk=blk.replace('''          · rw [hz]
            exact mixed_zero _ _''','''          · refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
            rw [qadd_zero]
            exact imInSpan_mono (fun g hg => List.mem_append_left _ hg) hbase''')
s=s[:start]+blk+s[end:]
start=s.index('/-- With all four cheap')
end=s.index('private theorem before_seventh',start)
blk=s[start:end]
startlen=blk.index('  let outs')
spanlen=blk.index('  obtain ⟨qs,gs')
blk=blk[startlen:]
blk=blk.replace('cheap_mixed p.ops hr','cheap_mixed base p.ops hr')
blk=blk.replace(') hzero',') hzero')
blk=blk.replace('Mixed qs gs (cOutIdx idx)','Mixed qs (base ++ gs) (cOutIdx idx)')
blk=blk.replace('  omega\n\n','  omega\n\n')
blk=blk.replace('  omega\n\n', '  omega\n\n')
# The final dimension bound counts the imported basis and the two vectors
# introduced by the most recent multiplication into cheap storage.
blk=blk.replace('  omega\n\n','  simp only [List.length_append] at hLW\n  omega\n\n')
# Keep the output-length subproof unchanged.
blk=blk.replace('    simp only [List.length_append] at hLW\n  omega','    omega')
s=s[:start]+'''/-- Four cheap outputs require an expensive quadratic operand outside any common
    image span of at most five vectors. The last multiplication into cheap
    storage leaves three other cells and contributes at most two vectors. -/
theorem four_cheap_exits_require_external (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (base : List LinVec) (hb : base.length ≤ 5) :
    0 < traceCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4
      (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨hlen,hpos,hnd⟩ := noDup_outputs_of_valid hc
  apply Nat.pos_of_ne_zero
  intro hzero
'''+blk+'''private theorem trace_external_nil_le (ops : List Inst) (m : Mem) :
    traceCount (fun v => ¬ ImInSpan [] (qOfPoly v)) 4 m ops ≤
      traceCount isQNonZero 4 m ops := by
  have imp : ∀ v : Poly, (¬ ImInSpan [] (qOfPoly v)) → isQNonZero v := by
    intro v hn hq
    apply hn
    rw [hq]
    exact imDimLe_zero.choose_spec.2 |> fun _ => by
      intro i
      change InSpan linXorMod [] (iota qZero i)
      have hi : iota qZero i = vZero := rfl
      rw [hi]
      exact inSpan_zero linXorMod []
  induction ops generalizing m with
  | nil => simp [traceCount]
  | cons i rest ih =>
    cases hs : stepInst m 0 i with
    | none => simp [traceCount, hs]
    | some mc =>
      obtain ⟨m', c'⟩ := mc
      simp only [traceCount, hs]
      have h : readPredCount (fun v => ¬ ImInSpan [] (qOfPoly v)) 4 m (instSrcs i) ≤
          readPredCount isQNonZero 4 m (instSrcs i) := by
        generalize instSrcs i = srcs
        induction srcs with
        | nil => simp [readPredCount, sumList]
        | cons a as ih =>
          simp only [readPredCount, sumList_cons] at ih ⊢
          cases hm : memGet m a with
          | none => simpa [hm] using ih
          | some v =>
            by_cases hb : 4 < a
            · by_cases hp : ¬ ImInSpan [] (qOfPoly v)
              · simpa [hm, hb, hp, imp v hp] using ih
              · simp [hm, hb, hp]
                omega
            · simpa [hm,hb] using ih
      have htail := ih m'
      omega

/-- With all four cheap cells committed to final outputs, one quadratic
    operand must have arrived from above the cheap tier. -/
theorem exit_or_spill (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    13 ≤ exitReadsAbove 4 p +
      traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨_,hpos,hnd⟩ := noDup_outputs_of_valid hc
  have hmin : 12 ≤ exitReadsAbove 4 p := by
    have h := countGt_ge_sub 4 p.outputs hpos hnd
    unfold exitReadsAbove
    omega
  by_cases h : exitReadsAbove 4 p = 12
  · have hspill := four_cheap_exits_require_external p hr hc h [] (by decide)
    have hle := trace_external_nil_le p.ops (List.zip p.inputs (symbolicInputs 4))
    omega
  · omega

'''+s[end:]
s=s.replace('''    exact imDimLe_zero.choose_spec.2 |> fun _ => by
      intro i
      change InSpan linXorMod [] (iota qZero i)
      have hi : iota qZero i = vZero := rfl
      rw [hi]
      exact inSpan_zero linXorMod []''','''    intro i
    change InSpan linXorMod [] (iota qZero i)
    have hi : iota qZero i = vZero := rfl
    rw [hi]
    exact inSpan_zero linXorMod []''')
end=s.index('end Matmul4x4.Proofs.ResidentCut')
s=s[:end]+'''/-- With one expensive quadratic read, the seventh-write overlap charges
    one fewer unit of suffix dimension than the uniform two-read estimate. -/
theorem overlap_single (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 1) :
    let m := List.zip p.inputs (symbolicInputs 4)
    95 ≤ 3 * traceNonMulQZero 4 m p.ops + traceMulQZero 4 m p.ops := by
  dsimp only
  obtain ⟨W1,W2,Q2,e,h1,he,h2,hQ,ht⟩ := overlap 4 p hlen hpos hnd hr hc
  change 24 ≤ 4 + W1 at h1
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
  rcases hcases with h | h | h | h | h | h <;>
    rw [h] at h2 he <;> simp [minDimLW] at h2 <;> omega

'''+s[end:]
p.write_text(s)
