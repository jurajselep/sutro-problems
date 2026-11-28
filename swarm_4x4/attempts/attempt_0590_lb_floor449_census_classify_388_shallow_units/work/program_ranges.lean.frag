/-- Bounds on the exact product list of any program at the new floor. -/
theorem program_ranges (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    let ws := collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs
    let vertices := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    26≤ws.length ∧ ws.length≤42 ∧ 40≤vertices ∧ vertices≤70 := by
  obtain ⟨freq,_,_,clean,h⟩ := program_counts p hv
  have floor := (Floor449Tiers.at_floor p hv cap).1
  rw [floor] at h
  obtain ⟨a,b,c,d,_⟩ := split_ranges h
  exact ⟨a,b,c,d⟩

