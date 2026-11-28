import Matmul4x4.Proofs.CheapScan
import Matmul4x4.Proofs.CleanBasis
import Matmul4x4.Proofs.CopyCharge
import Matmul4x4.Proofs.CheapForms
import Matmul4x4.Proofs.StrictIncidence

namespace Matmul4x4.Proofs.StrictTierCovers

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- Required cover size plus twice the number of essential products. -/
def incidence (c products : Nat) : Nat :=
  max (120 + c + (c + 3) / 4) (if products < 40 then 121 else 120)

private theorem round_cover {c : Nat} (ws : List (LinVec × LinVec)) (cc : List LinVec)
    (hs : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hc : ∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc)
    (h : 480 + 5*c ≤ 4*cc.length + 8*ws.length) :
    incidence c ws.length ≤ cc.length + 2*ws.length := by
  unfold incidence
  by_cases hp : ws.length < 40
  · have hm : ws.length < cc.length := by omega
    have he := StrictIncidence.strict_cover ws cc hs hc hm
    simp only [ite_eq_left hp, Nat.max_le]
    omega
  · simp only [ite_eq_right hp, Nat.max_le]
    omega

/-- One cover has to support both the frequent and the clean directions.
The cost of touching the remaining clean directions uses the same Hall budget. -/
private theorem same_cover {c d a k p : Nat}
    (hf : incidence c p ≤ k + 2*p) (hc : incidence d p ≤ k + 2*p)
    (ht : 32 ≤ d+a) :
    32+2*incidence c p ≤ c+2*k+a+4*p := by
  by_cases h : c ≤ d
  · have hm : (c+3)/4 ≤ (d+3)/4 := by omega
    unfold incidence at *
    by_cases hp : p < 40 <;> simp [hp] at * <;> omega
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
    round_cover ws cc (ExactProducts.spans_outputs p hr hc) hmem (FreshForms.frequent_operand_cover ws cc freq
      (ExactProducts.spans_outputs p hr hc) hmem nd hf)
  obtain ⟨full, cheap, hfull, hcheap, hsum⟩ := CheapScan.combined_cover S p hr
  obtain ⟨paired, hp, hpCost⟩ := CopyCharge.paired_cover S hs p hr
  obtain ⟨hall, hh, hhCost⟩ := CheapScan.hall_cover S p hr
  obtain ⟨d, htouch, hclean⟩ := CleanBasis.cover p hin hr hc hall hh
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := inc full hfull
    have h₂ := inc cheap hcheap
    dsimp only [m] at *
    omega
  · have h := inc paired hp
    dsimp only [m] at *
    omega
  · have h := same_cover (inc hall hh) (round_cover ws hall (ExactProducts.spans_outputs p hr hc) hh hclean) htouch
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
    round_cover ws cc (ExactProducts.spans_outputs p hr hc) hmem (FreshForms.frequent_operand_cover ws cc freq
      (ExactProducts.spans_outputs p hr hc) hmem nd hf)
  obtain ⟨cc, hmem, hcost⟩ := CopyCharge.covers S p hr
  obtain ⟨d, ht, hk⟩ := CleanBasis.cover p hin hr hc cc hmem
  have hsame := same_cover (inc cc hmem) (round_cover ws cc (ExactProducts.spans_outputs p hr hc) hmem hk) ht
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

end Matmul4x4.Proofs.StrictTierCovers
