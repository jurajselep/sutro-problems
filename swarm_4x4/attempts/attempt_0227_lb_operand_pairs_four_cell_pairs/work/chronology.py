from pathlib import Path
path=Path('candidate/lean/Matmul4x4/Proofs/CheapScan.lean')
s=path.read_text()
a=s.index('/-- The Hall contributions')
b=s.index('private def initialHallTokens',a)
s=s[:a]+'''/-- Contributions from one physical instruction. Multiplication sources
    are recorded before the write, including when they alias the destination. -/
private noncomputable def stepTokens (S : Nat) (out : List Nat) (rest : List Inst)
    (m m' : Mem) : Inst → List LinVec
  | .copy d a =>
    match memGet m a with
    | some v =>
      if S < a ∧ isQZero v ∧ lOfPoly v ≠ vZero then recordCheap S d v [] else []
    | none => []
  | .mul d a b =>
    match memGet m a, memGet m b, memGet m' d with
    | some v, some w, some z =>
      if decide (d ∈ qLiveExactBefore m' rest out ∧ qOfPoly z ≠ qZero) then
        outside S a v ++ outside S b w
      else []
    | _, _, _ => []
  | .add d .. | .sub d .. =>
    match memGet m' d with
    | some z =>
      if isQZero z ∧ lOfPoly z ≠ vZero then recordCheap S d z [] else []
    | none => []

private noncomputable def hallTokens (S : Nat) (out : List Nat) :
    Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (m', _) => stepTokens S out rest m m' i ++ hallTokens S out m' rest

private theorem reverse_recordCheap (S d : Nat) (v : Poly) (cheap : List LinVec) :
    (recordCheap S d v cheap).reverse = cheap.reverse ++ recordCheap S d v [] := by
  unfold recordCheap
  split <;> simp_all

''' +s[b:]
s=s.replace('hallTokens S p.outputs (initialMemory p) p.ops (initialHallTokens S (initialMemory p))','(initialHallTokens S (initialMemory p)).reverse ++ hallTokens S p.outputs (initialMemory p) p.ops')
s=s.replace('cc = hallTokens S out m ops cheap','cc = cheap.reverse ++ hallTokens S out m ops')
a=s.index('private theorem hallScan')
b=s.index('/-- Deduct all repeated',a)
t=s[a:b]
t=t.replace('⟨cheap, fun _ h => h,','⟨cheap.reverse, fun _ h => by simpa using h,')
t=t.replace('traceAddSubQZero], rfl⟩','traceAddSubQZero], by simp [hallTokens]⟩')
t=t.replace('hallTokens, hs0, hm, hz','hallTokens, stepTokens, hs0, hm, hz, reverse_recordCheap, List.append_assoc')
early="        obtain ⟨cc, hcsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' hc'\n"
t=t.replace(early,'')
start=t.index('          have hold : cc ⊆ extra ++ cc')
end=t.index('      | add d s t | sub d s t',start)
t=t[:start]+'''          let past := extra.reverse ++ cheap
          have hsub : cheap ⊆ past := fun _ h => List.mem_append_right _ h
          have hnew : Known (fun a => 0 < a ∧ a ≤ S) past (memSet m d p) :=
            write hc (ks' := past) hsub (fun _ hn => False.elim (hn hl))
          obtain ⟨cc, hcsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' hnew
          have h1 : lOfPoly v1 ∈ cc := by
            rcases operand_mem hc hspos hm1 hq1 hl1 with h | h
            · exact hcsub (List.mem_append_left _ (by simpa using List.mem_append_left (outside S t v2) h))
            · exact hcsub (hsub h)
          have h2 : lOfPoly v2 ∈ cc := by
            rcases operand_mem hc htpos hm2 hq2 hl2 with h | h
            · exact hcsub (List.mem_append_left _ (by simpa using List.mem_append_right (outside S s v1) h))
            · exact hcsub (hsub h)
          refine ⟨cc, hsub.trans hcsub, ?_, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact hmem _ h
          · simp only [past, List.length_append, List.length_reverse] at hcost
            simp only [List.length_cons]
            omega
          · simpa [past, hallTokens, stepTokens, hs0, hm1, hm2, memGet_memSet_eq, he, extra,
              List.reverse_append, List.append_assoc] using hledger
        · rename_i he
          obtain ⟨cc, hcsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' hc'
          exact ⟨cc, hcsub, hmem, by omega,
            by simpa [hallTokens, stepTokens, hs0, hm1, hm2, memGet_memSet_eq, he] using hledger⟩
''' + t[end:]
t=t.replace('hallTokens, hs0, memGet_memSet_eq, ← show _ = z from rfl, hz','hallTokens, stepTokens, hs0, memGet_memSet_eq, ← show _ = z from rfl, hz, reverse_recordCheap, List.append_assoc')
s=s[:a]+t+s[b:]
path.write_text(s)
