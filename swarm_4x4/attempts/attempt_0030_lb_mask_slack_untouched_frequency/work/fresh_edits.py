from pathlib import Path
a=Path(__file__).resolve().parent.parent
f=a/'candidate/lean/Matmul4x4/Proofs/FreshForms.lean'
s=f.read_text()
start=s.index('/-- Any list containing every operand direction')
s=s[:start]+s[start:].replace('    full-rank character selections.','''    full-rank character selections. An operand occurring at least four times
    covers at most fifteen selections and contributes at least five units of slack.''',1)
s=s.replace('theorem operand_cover (ws : List (LinVec × LinVec)) (ks : List LinVec)','theorem frequent_operand_cover (ws : List (LinVec × LinVec)) (ks frequent : List LinVec)')
s=s.replace('(hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks) : 120 ≤ ks.length + 2 * ws.length := by','''(hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hnd : frequent.Nodup)
    (hfreq : ∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) :
    480 + 5 * frequent.length ≤ 4 * ks.length + 8 * ws.length := by''')
s=s.replace('  have hb := CharacterCount.incidence CharacterRows.charBit','  have hb := CharacterCount.incidence_frequent CharacterRows.charBit')
s=s.replace('    rows CharacterRows.Row.u', '    (fun _ => rfl)\n    rows CharacterRows.Row.u')
s=s.replace('      exact List.mem_map.mpr ⟨r, hr, rfl⟩) hfull','''      exact List.mem_map.mpr ⟨r, hr, rfl⟩) hfull frequent hnd (by
      intro e he
      have h := hfreq e he
      rw [← hm, List.filter_map, List.length_map] at h
      exact h)''',1)
s=s.replace('''/-- The number of ordinary operation reads plus twice the essential product
    count is at least 176 plus twice the number of high-rank creations. -/
theorem general_reads''','''/-- Charge the repeated directions of the essential wedges in the direct read count. -/
theorem frequent_reads''')
s=s.replace('''    176 + 2 * (buildCreations m [] p.ops).length ≤
      opsReadsAbove 0 p + 2 * (collectEssMulWedges m p.ops p.outputs).length := by''','''    let ws := collectEssMulWedges m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      352 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * opsReadsAbove 0 p + 4 * ws.length := by''')
s=s.replace('  let ws := collectEssMulWedges m p.ops p.outputs\n  have hk', '  let ws := collectEssMulWedges m p.ops p.outputs\n  intro frequent hnd hfreq\n  have hk')
s=s.replace('have hd := operand_cover ws (ks ++ added) hspan (fun w hw => (hmem w hw).2)', 'have hd := frequent_operand_cover ws (ks ++ added) frequent hspan (fun w hw => (hmem w hw).2) hnd hfreq')
s=s.replace('  change 176 + 2 * (buildCreations m [] p.ops).length ≤ opsReadsAbove 0 p + 2 * ws.length','  change 352 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤ 2 * opsReadsAbove 0 p + 4 * ws.length')
s=s.replace('end Matmul4x4.Proofs.FreshForms','''theorem operand_cover (ws : List (LinVec × LinVec)) (ks : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks) : 120 ≤ ks.length + 2 * ws.length := by
  have h := frequent_operand_cover ws ks [] hspan hk .nil (by simp)
  simp only [List.length_nil] at h
  omega

theorem general_reads (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    176 + 2 * (buildCreations m [] p.ops).length ≤
      opsReadsAbove 0 p + 2 * (collectEssMulWedges m p.ops p.outputs).length := by
  have h := frequent_reads p hr hc [] .nil (by simp)
  simp only [List.length_nil] at h
  dsimp only
  omega

end Matmul4x4.Proofs.FreshForms''')
f.write_text(s)
