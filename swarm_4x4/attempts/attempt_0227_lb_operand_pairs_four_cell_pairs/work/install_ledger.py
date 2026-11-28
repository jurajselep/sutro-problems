from pathlib import Path
p = Path("candidate/lean/Matmul4x4/Proofs/CheapScan.lean")
s = Path("work/CheapScan.base").read_text()
at = s.index("private theorem hallScan")
s = s[:at] + '''/-- The Hall contributions before identifying equal directions. The accumulator
    records initial cheap directions and cheap writes. Exact product reads
    above the threshold contribute one entry per source slot. -/
private noncomputable def hallTokens (S : Nat) (out : List Nat) :
    Mem → List Inst → List LinVec → List LinVec
  | _, [], cheap => cheap
  | m, i :: rest, cheap =>
    match stepInst m 0 i with
    | none => cheap
    | some (m', _) =>
      match i with
      | .copy d a =>
        match memGet m a with
        | none => hallTokens S out m' rest cheap
        | some v =>
          if S < a ∧ isQZero v ∧ lOfPoly v ≠ vZero then
            hallTokens S out m' rest (recordCheap S d v cheap)
          else hallTokens S out m' rest cheap
      | .mul d a b =>
        match memGet m a, memGet m b, memGet m' d with
        | some v, some w, some z =>
          if decide (d ∈ qLiveExactBefore m' rest out ∧ qOfPoly z ≠ qZero) then
            (outside S a v ++ outside S b w) ++ hallTokens S out m' rest cheap
          else hallTokens S out m' rest cheap
        | _, _, _ => hallTokens S out m' rest cheap
      | .add d .. | .sub d .. =>
        match memGet m' d with
        | none => hallTokens S out m' rest cheap
        | some z =>
          if isQZero z ∧ lOfPoly z ≠ vZero then
            hallTokens S out m' rest (recordCheap S d z cheap)
          else hallTokens S out m' rest cheap

private def initialHallTokens (S : Nat) (m : Mem) : List LinVec :=
  (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))

def initialMemory (p : Program) : Mem := List.zip p.inputs (symbolicInputs 4)

/-- A single program-level ledger shared by the two Hall covers. -/
noncomputable def hallTokenLedger (S : Nat) (p : Program) : List LinVec :=
  hallTokens S p.outputs (initialMemory p) p.ops (initialHallTokens S (initialMemory p))

private noncomputable def uniqueDirections : List LinVec → List LinVec
  | [] => []
  | x :: xs => if x ∈ xs then uniqueDirections xs else x :: uniqueDirections xs

private theorem mem_uniqueDirections (x : LinVec) (xs : List LinVec) :
    x ∈ uniqueDirections xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueDirections]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · rw [uniqueDirections, if_pos h, ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e.symm ▸ h) id⟩
    · simp [uniqueDirections, h, ih]

private theorem uniqueDirections_sublist (xs : List LinVec) : uniqueDirections xs <+ xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa [uniqueDirections, h] using ih.cons x
    · simpa [uniqueDirections, h] using ih.cons_cons x

/-- Redundant Hall tokens. This includes an expensive exact source after a
    previous cheap residency and a charged write that restores residency. It
    can also count repeats that cause no gap in residency. -/
noncomputable def hallTokenReuses (S : Nat) (p : Program) : Nat :=
  (hallTokenLedger S p).length - (uniqueDirections (hallTokenLedger S p)).length

''' + s[at:]
base = s.index('private theorem hallScan')
end = s.index('/-- Match first cheap',base)
a = s[base:end]
a = a.replace('traceNonMulQZero 0 m ops + cancellationReads m ops) := by',
'''traceNonMulQZero 0 m ops + cancellationReads m ops) ∧
        cc = hallTokens S out m ops cheap := by''')
a = a.replace('traceNonMulQZero, cancellationReads, traceAddSubQZero]⟩',
'''traceNonMulQZero, cancellationReads, traceAddSubQZero], rfl⟩''')
a = a.replace('hsub, hmem, hcost⟩', 'hsub, hmem, hcost, hledger⟩')
a = a.replace('hcsub, hmem, hcost⟩', 'hcsub, hmem, hcost, hledger⟩')
a = a.replace('exact ⟨cc, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega⟩',
'''exact ⟨cc, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega,
            by simpa [hallTokens, hs0, hm, hz] using hledger⟩''')
a = a.replace('exact ⟨cc, hsub, hmem, by omega⟩',
'''exact ⟨cc, hsub, hmem, by omega,
            by simpa [hallTokens, hs0, hm, hz] using hledger⟩''')
a = a.replace('refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_⟩',
'''refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_, ?_⟩''')
a = a.replace('            omega\n        · exact ⟨cc, hcsub, hmem, by omega⟩',
'''            omega
          · simp [hallTokens, hs0, hm1, hm2, memGet_memSet_eq, he, extra, hledger]
        · rename_i he
          exact ⟨cc, hcsub, hmem, by omega,
            by simpa [hallTokens, hs0, hm1, hm2, memGet_memSet_eq, he] using hledger⟩''')
a = a.replace('exact ⟨cc,(recordCheap_subset S d z cheap).trans hsub,hmem,by omega⟩',
'''exact ⟨cc,(recordCheap_subset S d z cheap).trans hsub,hmem,by omega,
            by simpa [hallTokens, hs0, memGet_memSet_eq, ← show _ = z from rfl, hz] using hledger⟩''')
a = a.replace('exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega⟩',
'''exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega,
            by simpa [hallTokens, hs0, memGet_memSet_eq, ← show _ = z from rfl, hz] using hledger⟩''')
s = s[:base] + a + s[end:]
a = s.index('/-- Match first cheap')
b = s.index('/-- The clean initial',a)
s = s[:a] + '''/-- Deduct all repeated contributions from the arrival budget. -/
theorem hall_cover_reuses (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (initialMemory p) 0 p.ops = some (f,cf)) :
    let m := initialMemory p
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops + 2 * hallTokenReuses S p ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  let m := initialMemory p
  let cheap := initialHallTokens S m
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost, hcc⟩ := hallScan S p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  have hcLen : cheap.length = S := by simp [cheap, initialHallTokens]
  have hraw : cc = hallTokenLedger S p := hcc
  have hle := (uniqueDirections_sublist cc).length_le
  refine ⟨uniqueDirections cc, fun w hw => ⟨(mem_uniqueDirections _ _).mpr (hmem w hw).1,
    (mem_uniqueDirections _ _).mpr (hmem w hw).2⟩, ?_⟩
  rw [hallTokenReuses, ← hraw]
  dsimp only
  omega

/-- Match first cheap operand directions to arrivals while reserving one token
    for every quadratic-zero ADD/SUB source occurrence. -/
theorem hall_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  obtain ⟨cc,hmem,hcost⟩ := hall_cover_reuses S p hr
  dsimp only [initialMemory] at hcost
  exact ⟨cc, hmem, by dsimp only; omega⟩

''' + s[b:]
p.write_text(s)
