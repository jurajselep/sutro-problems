import Matmul4x4.Proofs.FortyCycleExclusion

namespace Matmul4x4.Proofs.ClosedCycleTiers
open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse Classical

def incidence (c p : Nat) := max (121+c) (SmallProductTierCovers.incidence c p)

theorem growth {c d p : Nat} (h : c≤d) : incidence c p + d ≤ incidence d p + c := by
  have base := SmallProductTierCovers.growth (p:=p) h
  unfold incidence
  omega

/-- Strengthen the floor for an empty frequent list. A nonempty list
already contributes at least one unit through the frequency rounding. -/
theorem cover_incidence (ws : List (LinVec × LinVec)) (cc freq : List LinVec)
    (hs : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hc : ∀ w∈ws,w.1∈cc ∧ w.2∈cc) (nd : freq.Nodup)
    (hf : ∀ e∈freq,4≤(ws.filter (fun w => decide (w.1=e ∨ w.2=e))).length) :
    incidence freq.length ws.length ≤ cc.length+2*ws.length := by
  have old := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger ws cc freq hs hc nd hf
  apply Nat.max_le.mpr
  refine ⟨?_,old⟩
  by_cases zero : freq.length=0
  · simpa only [zero,Nat.add_zero] using FortyCycleExclusion.cover_bound ws cc hs hc
  · have h := Nat.le_trans (Nat.le_max_left (StrictTierCovers.incidence freq.length ws.length) _) old
    unfold StrictTierCovers.incidence at h
    omega

theorem same_cover {c d a k p : Nat}
    (hf : incidence c p ≤ k+2*p) (hc : incidence d p ≤ k+2*p) (ht : 32 ≤ d+a) :
    32+2*incidence c p ≤ c+2*k+a+4*p := by
  by_cases h : c ≤ d
  · have hdelta := growth (p := p) h
    omega
  · omega

/-- These simultaneous restrictions use the same products and frequent
directions as the small-tier certificate. They hold at every positive tier. -/
theorem at_tier (S : Nat) (hs : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      2*incidence freq.length ws.length ≤ traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops +
        32 + S + 2*cancellationReads m p.ops + 4*ws.length ∧
      incidence freq.length ws.length ≤ S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +
        cancellationReads m p.ops + 2*ws.length ∧
      32+2*incidence freq.length ws.length ≤ freq.length +
        2*(S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) +
        4*ws.length := by
  intro m ws freq nd hf
  have inc (cc : List LinVec) (hmem : ∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) :
      incidence freq.length ws.length ≤ cc.length + 2*ws.length :=
    cover_incidence ws cc freq (ExactProducts.spans_outputs p hr hc) hmem nd hf
  obtain ⟨full, cheap, hfull, hcheap, hsum⟩ := CheapScan.combined_cover S p hr
  obtain ⟨paired, hp, hpCost⟩ := CopyCharge.paired_cover S hs p hr
  obtain ⟨hall, hh, hhCost⟩ := CheapScan.hall_cover S p hr
  obtain ⟨clean, cn, htouch, cfreq⟩ := CleanBasis.frequency p hin hr hc
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := inc full hfull
    have h₂ := inc cheap hcheap
    dsimp only [m] at *
    omega
  · have h := inc paired hp
    dsimp only [m] at *
    omega
  · have h := same_cover (inc hall hh) (cover_incidence ws hall clean (ExactProducts.spans_outputs p hr hc) hh cn cfreq) htouch
    dsimp only [m] at *
    omega

/-- The same per-cover rounding sharpens the reserve for high-rank output
creations in both the cheap operand and the copy-charge bounds. -/
theorem creation_reserve (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let recs := buildCreations m [] p.ops
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      32+2*incidence freq.length ws.length+2*recs.length ≤
        freq.length + opsReadsAbove 0 p + traceNonMulQZero 0 m p.ops +
          2*(traceMulQZero S m p.ops + S) + 2*ws.length ∧
      2*incidence freq.length ws.length+2*recs.length ≤
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S + 2*ws.length ∧
      (2*incidence freq.length ws.length+2*recs.length <
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S + 2*ws.length ∨
       2*incidence freq.length ws.length ≤ traceNonMulQZero 0 m p.ops +
         traceMulQZero S m p.ops + 32 + S + 4*ws.length) := by
  intro m ws recs freq nd hf
  have inc (cc : List LinVec) (hmem : ∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) :
      incidence freq.length ws.length ≤ cc.length + 2*ws.length :=
    cover_incidence ws cc freq (ExactProducts.spans_outputs p hr hc) hmem nd hf
  obtain ⟨cc, hmem, hcost⟩ := CopyCharge.covers S p hr
  obtain ⟨clean, cn, ht, cfreq⟩ := CleanBasis.frequency p hin hr hc
  have hsame := same_cover (inc cc hmem) (cover_incidence ws cc clean (ExactProducts.spans_outputs p hr hc) hmem cn cfreq) ht
  have hsub := ExactProducts.sublist p.ops m p.outputs
  have hlen := hsub.length_le
  obtain ⟨full, cheap, hfull, hcheap, hsum, hcharge⟩ := CheapScan.covers S p hr
  have h₁ := inc full (fun w hw => hfull w (hsub.subset hw))
  have h₂ := inc cheap (fun w hw => hcheap w (hsub.subset hw))
  dsimp only [m,ws,recs] at *
  refine ⟨by omega, by omega, ?_⟩
  rcases hcharge with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

#print axioms at_tier
#print axioms creation_reserve
end Matmul4x4.Proofs.ClosedCycleTiers
