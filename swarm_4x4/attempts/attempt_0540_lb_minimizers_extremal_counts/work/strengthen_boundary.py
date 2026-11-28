from pathlib import Path
proof = Path("candidate/lean/Matmul4x4/Proofs/RankLossResult.lean")
src = proof.read_text()
src = src.replace("theorem rank_loss_live (", "theorem rank_loss_live_with_pivot (", 1)
src = src.replace("      35 ≤ (liveTau (i :: tail) p.outputs).length := by",
    "      36 ≤ (liveTau (i :: tail) p.outputs).length + (if isMulInst i then 1 else 0) := by",1)
src = src.replace("""  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill""", """  let seeds := if isMulInst i then [proj ((memGet next (instDst i)).getD [])] else []
  have hg : ∀ pre j rest m₁ m₂ c₁ c₂, i :: tail = pre ++ j :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ j = some (m₂,c₂) →
      MulPorts proj seeds j m₁ m₂ := by
    intro prefix j rest before after cb ca split run step
    by_cases mul : isMulInst i = true
    · simpa [seeds, mul] using
        (RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
          prefix j rest before after cb ca split run step)
    · intro hj v hv
      cases prefix with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at split
        exact False.elim (mul (split.1 ▸ hj))
      | cons head prefix =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, ht'⟩ := split
        simp only [runOps, hs] at run
        have degrees := runOps_preserves_validDeg prefix run (stepInst_preserves_validDeg hd hs)
        cases j with
        | mul d s t =>
          have zero := RankLossGates.product_projects_zero dual coord hz hadd degrees step
            (fun a w ha hw hq => hkill _ (ht' ▸ SuffixTrace.read_mem prefix rest run step ha hw hq)) hv
          change InSpan portSpace seeds (rankLossProjection dual coord v)
          rw [zero]
          exact inSpan_zero portSpace _ 
        | add | sub | copy => contradiction""")
src = src.replace("""  simp only [seeds, List.length_cons, List.length_nil] at hcut
  omega

theorem rank_loss_reads""","""  simpa only [seeds, List.length_ite, List.length_cons, List.length_nil, Nat.zero_add] using hcut

theorem rank_loss_live (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c' f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧ runOps next c' tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      35 ≤ (liveTau (i :: tail) p.outputs).length := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,width⟩ :=
    rank_loss_live_with_pivot p hv
  exact ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,by split at width <;> omega⟩

theorem rank_loss_reads""")
proof.write_text(src)
