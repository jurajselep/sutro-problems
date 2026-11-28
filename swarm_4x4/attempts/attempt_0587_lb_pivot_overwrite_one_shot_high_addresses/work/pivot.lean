
/-- A pivot result which occurs in a later operand or the outputs must
overwrite a current operand, at a repeatable address. -/
theorem cap449_read_pivot (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    ∃ pre tail d a b, p.ops=pre ++ .mul d a b :: tail ∧
      countGt 25 (allSrcs pre)=0 ∧ countGt 16 (allSrcs pre)≤1 ∧
      (d ∈ allSrcs tail ++ p.outputs → (d=a ∨ d=b) ∧ d≤25) := by
  obtain ⟨pre,tail,d,a,b,hp,hi,mid,live⟩ := cap449_all_read_addresses_live p hv cap
  refine ⟨pre,tail,d,a,b,hp,hi,mid,?_⟩
  intro later
  have split : Floor449Tiers.reads p = allSrcs pre ++ [a,b] ++ (allSrcs tail ++ p.outputs) := by
    simp [Floor449Tiers.reads,hp,allSrcs_append,allSrcs,instSrcs,List.append_assoc]
  have inStream : d ∈ Floor449Tiers.reads p := split ▸ List.mem_append_right _ later
  have h := (mem_dedupNat _).mp ((live d).mpr inStream)
  have operand : d=a ∨ d=b := by
    simpa [liveAt,readBeforeWrite,instSrcs,instDst] using h
  refine ⟨operand,?_⟩
  apply Nat.le_of_not_gt
  intro big
  have nd := (Floor449Tiers.global_addresses p hv cap).2.2
  rw [split,List.filter_append] at nd
  have incompatible := List.nodup_append.mp nd
  have before : d ∈ (allSrcs pre ++ [a,b]).filter (fun x => decide (25<x)) :=
    List.mem_filter.mpr ⟨List.mem_append_right _ (by simpa using operand), decide_eq_true big⟩
  exact incompatible.2.2 d before d (List.mem_filter.mpr ⟨later,decide_eq_true big⟩) rfl

#print axioms cap449_read_pivot

