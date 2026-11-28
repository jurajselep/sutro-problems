from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/ResidentCut.lean')
s=p.read_text()
at=s.index('private theorem cheap_mixed')
s=s[:at]+'''private def cheapMul (i : Inst) : Bool :=
  isMulInst i && decide (instDst i ≤ 4)

/-- Count reads strictly after the last multiplication writing a cheap cell.
    When there is no such multiplication, the cut is the initial state. -/
noncomputable def terminalTraceCount (P : Poly → Prop) : Mem → List Inst → Nat
  | _, [] => 0
  | m, i :: ops =>
    let tail := match stepInst m 0 i with
      | none => 0
      | some (m', _) => terminalTraceCount P m' ops
    if (i :: ops).any cheapMul then tail
    else readPredCount P 4 m (instSrcs i) + tail

theorem terminalTraceCount_le (P : Poly → Prop) (ops : List Inst) (m : Mem) :
    terminalTraceCount P m ops ≤ traceCount P 4 m ops := by
  induction ops generalizing m with
  | nil => simp [terminalTraceCount, traceCount]
  | cons i rest ih =>
    cases hs : stepInst m 0 i with
    | none =>
      simp only [terminalTraceCount, traceCount, hs]
      split <;> omega
    | some mc =>
      obtain ⟨m', c'⟩ := mc
      simp only [terminalTraceCount, traceCount, hs]
      have h := ih m'
      split <;> omega

'''+s[at:]
a=s.index('private theorem cheap_mixed')
b=s.index('private theorem expected_quad',a)
blk=s[a:b]
blk=blk.replace('traceCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4','terminalTraceCount (fun v => ¬ ImInSpan base (qOfPoly v))')
blk=blk.replace('(hm : ∀ a v,','(hm : ops.any cheapMul = false → ∀ a v,',1)
blk=blk.replace('hr.1 ▸ hm⟩','hr.1 ▸ hm rfl⟩',1)
blk=blk.replace('''      simp only [traceCount, hs0] at hcost
      have hhead : readPredCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4 m (instSrcs i) = 0 := by omega
      have htail : terminalTraceCount (fun v => ¬ ImInSpan base (qOfPoly v)) m' ops = 0 := by omega''','''      simp only [terminalTraceCount, hs0] at hcost
      have htail : terminalTraceCount (fun v => ¬ ImInSpan base (qOfPoly v)) m' ops = 0 := by
        split at hcost <;> omega''')
blk=blk.replace('          intro a x ha1 ha4 hx','          intro _ a x ha1 ha4 hx',1)
blk=blk.replace('''        intro a v ha1 ha4 hv''','''        intro ht a v ha1 ha4 hv
        have hi : cheapMul i = false := by
          unfold cheapMul
          cases hh : isMulInst i
          · rfl
          · have hn : ¬ instDst i ≤ 4 := fun hp => hchange ⟨hh,hp⟩
            simp [hh, hn]
        have hnone : (i :: ops).any cheapMul = false := by simp [hi, ht]
        have hhead : readPredCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4 m (instSrcs i) = 0 := by
          simp only [hnone, Bool.false_eq_true, if_false] at hcost
          omega''',1)
blk=blk.replace('exact hm s w','exact hm hnone s w',1).replace('exact hm a v','exact hm hnone a v',1)
s=s[:a]+blk+s[b:]
s=s.replace('''    0 < traceCount (fun v => ¬ ImInSpan base (qOfPoly v)) 4
      (List.zip p.inputs (symbolicInputs 4)) p.ops := by''','''    0 < terminalTraceCount (fun v => ¬ ImInSpan base (qOfPoly v))
      (List.zip p.inputs (symbolicInputs 4)) p.ops := by''',1)
s=s.replace('(fun a v _ _ hv => by rw','(fun _ a v _ _ hv => by rw',1)
s=s.replace('''    have hle := trace_external_nil_le''','''    have hcut := terminalTraceCount_le (fun v => ¬ ImInSpan [] (qOfPoly v))
      p.ops (List.zip p.inputs (symbolicInputs 4))
    have hle := trace_external_nil_le''')
p.write_text(s)
