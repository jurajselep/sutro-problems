from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/ResidentCut.lean')
s=p.read_text()
i=s.index('private theorem cheap_mixed')
s=s[:i]+'''/-- Only an expensive quadratic read writing into the four cheap cells can
    introduce a quadratic direction into their local calculation. -/
private noncomputable def cheapWriteReads (m : Mem) : List Inst → Nat
  | [] => 0
  | i :: tail =>
    (if instDst i ≤ 4 then readPredCount isQNonZero 4 m (instSrcs i) else 0) +
      match stepInst m 0 i with
      | some (m', _) => cheapWriteReads m' tail
      | none => 0

private theorem cheapWriteReads_le (m : Mem) (ops : List Inst) :
    cheapWriteReads m ops ≤ traceCount isQNonZero 4 m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons i tail ih =>
    simp only [cheapWriteReads, traceCount]
    split
    · split <;> simp_all
    · split <;> simp_all [Nat.le_add_left_of_le]

private theorem cheapWriteReads_append {m mid f : Mem} {c c' cf : Nat}
    (pre tail : List Inst)
    (hpre : runOps m c pre = some (mid, c'))
    (htail : runOps mid c' tail = some (f, cf)) :
    cheapWriteReads m (pre ++ tail) = cheapWriteReads m pre + cheapWriteReads mid tail := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    simp [cheapWriteReads]
  | cons i pre ih =>
    simp only [runOps] at hpre
    cases hs : stepInst m c i with
    | none => simp [hs] at hpre
    | some res =>
      obtain ⟨m', c''⟩ := res
      rw [hs] at hpre
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, cheapWriteReads, hs0, ih hpre, Nat.add_assoc]

'''+s[i:]
s=s.replace('(hcost : traceCount isQNonZero 4 m ops = 0)', '(hcost : cheapWriteReads m ops = 0)',1)
s=s.replace('      simp only [traceCount, hs0] at hcost\n      have hhead : readPredCount isQNonZero 4 m (instSrcs i) = 0 := by omega\n      have htail : traceCount isQNonZero 4 m\' ops = 0 := by omega', '''      simp only [cheapWriteReads, hs0] at hcost
      have htail : cheapWriteReads m' ops = 0 := by omega''')
s=s.replace('          apply mixed_of_step hs _ hn hv\n          intro s w hmem hw', '''          apply mixed_of_step hs _ hn hv
          have hhead : readPredCount isQNonZero 4 m (instSrcs i) = 0 := by
            rw [if_pos ha4] at hcost
            omega
          intro s w hmem hw''',1)
start=s.index('/-- With all four cheap cells')
end=s.index('private theorem next_permanent_write',start)
original=s[start:end]
mid=original.index('  let outs :=')
new='''private theorem four_cheap_requires_import (p : Program) {m f : Mem} {c cf : Nat}
    {ops : List Inst}
    (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hzero : cheapWriteReads m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} (hq : qs.length ≤ 3) (hg : gs.length ≤ 2)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    False := by
  obtain ⟨hlen,hpos,_⟩ := noDup_outputs_of_valid hc
'''+original[mid:]
old_call=new[new.index('  obtain ⟨qs,gs,hq,hg,hm⟩'):new.index('  obtain ⟨_,_,hout⟩')]
new=new.replace(old_call,'''  obtain ⟨qs,gs,hq,hg,hm⟩ := cheap_mixed ops hr hd hzero hq hg hm
''')
new += original[:mid]+'''  exact four_cheap_requires_import p hr hc he
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
    (Nat.eq_zero_of_le_zero (hzero ▸ cheapWriteReads_le m p.ops))
    (qs := []) (gs := []) (by decide) (by decide)
    (fun a v _ _ hv => by rw [(initMem_validDeg_and_qZero p.inputs a v hv).2]; exact mixed_zero _ _)

'''
s=s[:start]+new+s[end:]
p.write_text(s)
