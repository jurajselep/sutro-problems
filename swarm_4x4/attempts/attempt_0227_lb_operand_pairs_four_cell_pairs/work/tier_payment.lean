/-- Pay the last-copy charges out of the same Hall cover used for the
frequent directions and the initial ADD/SUB touches. -/
theorem loss_at_tier_of_cover (strong : StrongerCover) (S : Nat)
    (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      32 + 2 * incidence freq.length ws.length + 2 * CheapScan.lossCharges S p ≤ freq.length +
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) +
        4 * ws.length := by
  intro m ws freq nd hf
  obtain ⟨hall, hh, budget⟩ := CheapScan.hall_cover_loss S p hr
  obtain ⟨clean, cn, touch, cfreq⟩ := CleanBasis.frequency p hin hr hc
  have span := ExactProducts.spans_outputs p hr hc
  have hfreq := cover_incidence strong ws hall freq span hh nd hf
  have hclean := cover_incidence strong ws hall clean span hh cn cfreq
  have merged := same_cover hfreq hclean touch
  dsimp only [CheapScan.initialMemory, m, ws] at budget merged ⊢
  omega

