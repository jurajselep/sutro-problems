
private def blocks : List (List Inst × Nat) := [(block0, 18), (block1, 34)]
private theorem certified : Partition 4 bestProgram.outputs init.1 init.2 blocks :=
  ⟨certificate0, state1.1, state1.2, rfl,
    certificate1, _, _, rfl, trivial⟩

theorem frozen_joint_imports : 44 ≤ importCount 4 bestProgram.ops :=
  program_budget bestProgram 4 blocks rfl certified

theorem frozen_five_obligations : 1 ≤ importCount 4 block2 :=
  window_budget (m := state2.1) (c := state2.2)
    (f := (advance state2 block2).1) (cf := (advance state2 block2).2) rfl certificate2

#print axioms frozen_joint_imports
#print axioms frozen_five_obligations

private def controlPre : List Inst :=
  [.copy 104 4, .mul 4 1 2, .copy 100 4, .copy 4 104, .mul 101 1 2, .mul 102 3 4]
private def controlWindow (instruction : Inst) : List Inst :=
  [.mul 101 1 2, .mul 102 3 4, instruction, .copy 103 4]
private def controlPost : List Inst := .copy 4 104 :: bestProgram.ops
private def controlProgram (instruction : Inst) : Program :=
  { bestProgram with ops := controlPre ++ (controlWindow instruction ++ controlPost) }
private def controlCut := advance init controlPre
private def reload : Inst := .copy 4 100
private def recompute : Inst := .mul 4 1 2

theorem valid_reload : ValidMatmul4x4 (controlProgram reload) := by rfl
theorem valid_recompute : ValidMatmul4x4 (controlProgram recompute) := by rfl
theorem reload_score : (controlProgram reload).cost = 720 := by decide
theorem recompute_score : (controlProgram recompute).cost = 713 := by decide

private theorem reload_certificate : Certificate 4 [] controlCut.1 (controlWindow reload) 5 := by
  exact sampled 5 [0, 1, 2, 3, 4] [[[16]], [[8]], [[0]], [[4]], [[8,16]]]
    (by decide) (by decide) (by decide) (by decide)

theorem control_forces_import : 1 ≤ importCount 4 (controlWindow reload) :=
  valid_window_budget valid_reload rfl rfl reload_certificate

theorem recompute_no_import : importCount 4 (controlWindow recompute) = 0 := rfl

theorem recompute_cannot_certify_five :
    ¬ Certificate 4 [] controlCut.1 (controlWindow recompute) 5 := by
  intro h
  have hc := valid_window_budget valid_recompute rfl
    (show runOps init.1 init.2 controlPre = some controlCut from rfl) h
  rw [recompute_no_import] at hc
  omega

#print axioms control_forces_import
#print axioms recompute_cannot_certify_five

private def crossingValues : List Poly :=
  demands 4 [] controlCut.1 (controlWindow reload)

theorem five_distinct_crossing_values :
    crossingValues.length = 5 ∧
    (∀ i j : Fin crossingValues.length, i ≠ j →
      nthDef [] crossingValues i.val ≠ nthDef [] crossingValues j.val) ∧
    ∀ i : Fin crossingValues.length,
      nthDef [] crossingValues i.val ∈ demands 4 [] init.1 controlPre ∧
      nthDef [] crossingValues i.val ∈ demands 4 [] controlCut.1 (controlWindow reload) ∧
      nthDef [] crossingValues i.val ∈ demands 4 [] controlCut.1 (controlWindow recompute) := by
  refine ⟨rfl, by decide, ?_⟩
  have seen : ∀ i : Fin crossingValues.length,
      (demands 4 [] init.1 controlPre).contains (nthDef [] crossingValues i.val) = true ∧
      (demands 4 [] controlCut.1 (controlWindow reload)).contains (nthDef [] crossingValues i.val) = true ∧
      (demands 4 [] controlCut.1 (controlWindow recompute)).contains (nthDef [] crossingValues i.val) = true := by
    decide
  intro i
  obtain ⟨hpre, hr, hc⟩ := seen i
  exact ⟨List.contains_iff_mem.mp hpre, List.contains_iff_mem.mp hr, List.contains_iff_mem.mp hc⟩

theorem frozen_import_count : importCount 4 bestProgram.ops = 44 := rfl

#print axioms five_distinct_crossing_values
