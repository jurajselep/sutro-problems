from pathlib import Path
p = Path('candidate/lean/Matmul4x4/Proofs/CheapScan.lean')
base = p.read_text()
start = base.index('private theorem hallScan')
end = base.index('/-- Match first cheap', start)
s = base[start:end]
s = s.replace('(out : List Nat) (cheap : List LinVec),', '(out : List Nat) (cheap : List LinVec) (past : List Mem),')
s = s.replace('cheap m →\n      ∃ cc', 'cheap m → CoversPast S past cheap →\n      ∃ cc')
s = s.replace('2 * cc.length + traceAddSubQZero m ops ≤', '2 * (cc.length + operandReturns S past m ops) + traceAddSubQZero m ops ≤')
s = s.replace('out cheap _ _ _','out cheap past _ _ _ _')
s = s.replace('by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero]', 'by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, operandReturns]')
s = s.replace('out cheap hr hvd hc', 'out cheap past hr hvd hc hPast')
s = s.replace('ih out _ hr hvd\' (write_cheap (d := d) (v := v) hc)', "ih out _ (m :: past) hr hvd' (writeFresh (d := d) (v := v) hc)\n            (advancePast hPast hc (recordFresh_subset S d v cheap))")
s = s.replace('recordCheap_length S d v cheap', 'recordFresh_payment (m := m) (d := d) (v := v) hPast')
s = s.replace('recordCheap_subset S d v cheap', 'recordFresh_subset S d v cheap')
s = s.replace('ih out _ hr hvd\' hc\'', "ih out _ (m :: past) hr hvd' hc' (advancePast hPast hc (fun _ h => h))")
s = s.replace('ih out _ hr hvd\' (write_cheap (d := d) (v := z) hc)', "ih out _ (m :: past) hr hvd' (writeFresh (d := d) (v := z) hc)\n            (advancePast hPast hc (recordFresh_subset S d z cheap))")
s = s.replace('recordCheap_length S d z cheap', 'recordFresh_payment (m := m) (d := d) (v := z) hPast')
s = s.replace('recordCheap_subset S d z cheap', 'recordFresh_subset S d z cheap')
s = s.replace('simp only [collectEssMulWedgesExact,', 'simp only [operandReturns, collectEssMulWedgesExact,')
tag = "          exact ⟨cc, hsub, hmem, by omega⟩"
s = s.replace(tag, """          have hzero := noReturn (S := S) (past := past) (d := d) (v := v) (m := m)
            (fun _ hq hl => ⟨s,v,⟨hpos, by omega⟩,hm,hq,hl,rfl⟩)
          exact ⟨cc, hsub, hmem, by rw [hzero]; omega⟩""", 1)
# Derive the source tier explicitly from the three-part negative hypothesis.
s = s.replace('⟨hpos, by omega⟩,hm,hq,hl,rfl⟩)', '⟨hpos, Nat.le_of_not_gt (fun h => hz ⟨h,hq,hl⟩)⟩,hm,hq,hl,rfl⟩)')
s = s.replace('        split\n        · rename_i he', '''        have hzero := noReturn (S := S) (past := past) (d := d) (v := p) (m := m)
          (fun _ _ hn => False.elim (hn hl))
        rw [hzero]
        split
        · rename_i he''')
s = s.replace('          exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega⟩', '''          have hzero := noReturn (S := S) (past := past) (d := d) (v := z) (m := m)
            (fun _ hq hl => False.elim (hz ⟨hq,hl⟩))
          exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost hzero; rw [hzero]; omega⟩''')
# Strengthen the exported cover while keeping existing clients compatible.
b = base[end:base.index('/-- The clean initial',end)]
b2 = b.replace('theorem hall_cover ', 'theorem hall_cover_returns ')
b2 = b2.replace('2 * cc.length', '2 * (cc.length + operandReturns S [] m p.ops)')
b2 = b2.replace('hallScan S p.ops p.outputs cheap hr','hallScan S p.ops p.outputs cheap [] hr')
b2 = b2.replace('v hm).1) hc','v hm).1) hc (by simp [CoversPast, PastAvailable])')
b3 = b[:b.index(' := by\n  let m')] + ''' := by
  obtain ⟨cc, hmem, hcost⟩ := hall_cover_returns S p hr
  exact ⟨cc, hmem, by dsimp only at hcost ⊢; omega⟩

'''
p.write_text(base[:start] + Path('work/arrival_helpers.lean').read_text() + s + b2 + b3 + base[base.index('/-- The clean initial',end):])
