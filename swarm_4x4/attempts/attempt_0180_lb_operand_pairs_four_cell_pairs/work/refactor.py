from pathlib import Path
p = Path('candidate/lean/Matmul4x4/Proofs/CopyCharge.lean')
s = p.read_text()
i = s.index('private theorem pair_scan')
start, s = s[:i], s[i:]
new = '''/-- The high-address operand log retains individual source occurrences. -/
noncomputable def highReadDirections (S : Nat) (m : Mem) (srcs : List Nat) : List LinVec :=
  srcs.filterMap (fun a => (memGet m a).bind fun v =>
    if S < a ∧ isQZero v then some (lOfPoly v) else none)

theorem mem_highReadDirections {S a : Nat} {m : Mem} {srcs : List Nat} {v : Poly}
    (ha : a ∈ srcs) (hm : memGet m a = some v) (hS : S < a) (hz : isQZero v) :
    lOfPoly v ∈ highReadDirections S m srcs :=
  List.mem_filterMap.mpr ⟨a, ha, by simp [hm, hS, hz]⟩

theorem length_highReadDirections (S : Nat) (m : Mem) (srcs : List Nat) :
    (highReadDirections S m srcs).length = readPredCount isQZero S m srcs := by
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    cases hm : memGet m a with
    | none => simpa [highReadDirections, readPredCount, sumList_cons, hm] using ih
    | some v =>
      by_cases h : S < a ∧ isQZero v <;>
        simp [highReadDirections, readPredCount, sumList_cons, hm, h, b2n] at ih ⊢ <;> omega

noncomputable def highMulDirections (S : Nat) : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest =>
    (if isMulInst i then highReadDirections S m (instSrcs i) else []) ++
      match stepInst m 0 i with
      | some (next, _) => highMulDirections S next rest
      | none => []

theorem length_highMulDirections (S : Nat) (m : Mem) (ops : List Inst) :
    (highMulDirections S m ops).length = traceMulQZero S m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [highMulDirections, traceMulQZero, List.length_append]
    congr 1
    · split <;> simp [length_highReadDirections]
    · split <;> simp [ih]

'''
s = s.replace('w.1 ∈ cc ∧ w.2 ∈ cc) ∧\n        cc.length ≤ cheap.length + traceMulQZero S m ops +','w.1 ∈ cc ++ highMulDirections S m ops ∧\n          w.2 ∈ cc ++ highMulDirections S m ops) ∧\n        cc.length ≤ cheap.length +', 1)
s = s.replace('traceNonMulQZero, cancellationReads]⟩','traceNonMulQZero, cancellationReads]⟩',1)
s = s.replace('simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,','simp only [collectEssMulWedgesExact, highMulDirections, traceMulQZero, traceNonMulQZero, cancellationReads,')
s = s.replace('isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]', 'isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add, List.nil_append]')
first=s.index("        simp only [collectEssMulWedgesExact, highMulDirections, traceMulQZero, traceNonMulQZero, cancellationReads,", s.index("      | mul d s t =>"))
last=s.index('      | add d s t | sub d s t =>',first)
s=s[:first]+'''        simp only [collectEssMulWedgesExact, highMulDirections, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, hm1, hm2, memGet_memSet_eq, ite_true, Nat.zero_add]
        have hold : cc ++ highMulDirections S (memSet m d p) rest ⊆
            cc ++ (highReadDirections S m (instSrcs (.mul d s t)) ++
              highMulDirections S (memSet m d p) rest) := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_append_right _ h)
        refine ⟨cc, hcsub, ?_, hcost⟩
        split
        · rename_i he
          have hn := (of_decide_eq_true he).2
          have hw : wedge (lOfPoly v1) (lOfPoly v2) ≠ qZero := hq ▸ hn
          obtain ⟨hq1,hq2⟩ := hq0 hn
          have hport (a : Nat) (v : Poly) (ha : a ∈ instSrcs (.mul d s t))
              (hpos : 0 < a) (hm : memGet m a = some v) (hz : isQZero v)
              (hl : lOfPoly v ≠ vZero) :
              lOfPoly v ∈ cc ++ (highReadDirections S m (instSrcs (.mul d s t)) ++
                highMulDirections S (memSet m d p) rest) := by
            by_cases hh : S < a
            · exact List.mem_append_right _ (List.mem_append_left _ (mem_highReadDirections ha hm hh hz))
            · exact List.mem_append_left _ (hcsub (hc a v ⟨hpos, by omega⟩ hm hz hl))
          intro w hm
          rcases List.mem_cons.mp hm with rfl | h
          · exact ⟨hport _ _ (by simp [instSrcs]) hspos hm1 hq1
                (fun e => hw (e ▸ (zero_wedge _).1)),
              hport _ _ (by simp [instSrcs]) htpos hm2 hq2
                (fun e => hw (e ▸ (zero_wedge _).2))⟩
          · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
        · exact fun w h => ⟨hold (hmem w h).1, hold (hmem w h).2⟩
'''+s[last:]
# Preserve instSrcs inside highReadDirections only for MUL, where the proof
# already supplied the explicit address list via the source lemma.
s=s.replace('Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, decide_eq_true_eq]', 'Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, decide_eq_true_eq, List.nil_append]')
i=s.index('/-- Both sources')
s=s[:i]+s[i:].replace('theorem paired_cover','theorem paired_events',1).replace('w.1 ∈ cc ∧ w.2 ∈ cc) ∧\n      cc.length ≤ S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +','w.1 ∈ cc ++ highMulDirections S m p.ops ∧\n      w.2 ∈ cc ++ highMulDirections S m p.ops) ∧\n      cc.length ≤ S + traceNonMulQZero 1 m p.ops +',1)
i=s.index('\nend Matmul4x4.Proofs.CopyCharge')
s=s[:i]+'''
/-- Each high multiplication operand pays one port in the uncompressed cover. -/
theorem paired_cover (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      cc.length ≤ S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +
        cancellationReads m p.ops := by
  obtain ⟨events, hmem, hlen⟩ := paired_events S hS p hr
  refine ⟨events ++ highMulDirections S _ p.ops, hmem, ?_⟩
  rw [List.length_append, length_highMulDirections]
  omega
'''+s[i:]
p.write_text(start+new+s)
