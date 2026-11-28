import Matmul4x4.Proofs.StrictTierCovers
import Matmul4x4.Proofs.FrequentCoverResult

namespace Matmul4x4.Proofs.NearTierCovers

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- The field-character surplus is applied to each frequency set on the same physical wedges. -/
def StrongerCover : Prop := ∀ (ws : List (LinVec × LinVec)) (cc freq : List LinVec),
  (∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) →
  (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) → freq.Nodup →
  (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
  4*ws.length < 152+3*freq.length+(freq.length+3)/4 →
  485+5*freq.length ≤ 4*cc.length+8*ws.length

def incidence (c products : Nat) : Nat :=
  max (StrictTierCovers.incidence c products)
    (if 4*products < 152+3*c+(c+3)/4 then 122+c+c/4 else 0)

/-- The increase in the joint floor pays for each additional frequent direction. -/
theorem growth {c d p : Nat} (h : c ≤ d) : incidence c p + d ≤ incidence d p + c := by
  have hs : StrictTierCovers.incidence c p + d ≤ StrictTierCovers.incidence d p + c := by
    unfold StrictTierCovers.incidence
    by_cases hp : p < 40 <;> simp [hp] <;> omega
  unfold incidence
  by_cases hc : 4*p < 152+3*c+(c+3)/4
  · have hd : 4*p < 152+3*d+(d+3)/4 := by omega
    simp only [ite_eq_left hc, ite_eq_left hd]
    omega
  · simp only [ite_eq_right hc, Nat.max_zero]
    have hm := Nat.le_max_left (StrictTierCovers.incidence d p)
      (if 4*p < 152+3*d+(d+3)/4 then 122+d+d/4 else 0)
    omega

private theorem cover_incidence (strong : StrongerCover)
    (ws : List (LinVec × LinVec)) (cc freq : List LinVec)
    (hs : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hc : ∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) (nd : freq.Nodup)
    (hf : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) :
    incidence freq.length ws.length ≤ cc.length+2*ws.length := by
  have h := FreshForms.frequent_operand_cover ws cc freq hs hc nd hf
  apply Nat.max_le.mpr
  constructor
  · unfold StrictTierCovers.incidence
    by_cases hp : ws.length < 40
    · have hm : ws.length < cc.length := by omega
      have he := StrictIncidence.strict_cover ws cc hs hc hm
      simp only [ite_eq_left hp, Nat.max_le]
      omega
    · simp only [ite_eq_right hp, Nat.max_le]
      omega
  · split
    · rename_i visible
      have he := strong ws cc freq hs hc nd hf visible
      omega
    · omega

theorem same_cover {c d a k p : Nat}
    (hf : incidence c p ≤ k+2*p) (hc : incidence d p ≤ k+2*p) (ht : 32 ≤ d+a) :
    32+2*incidence c p ≤ c+2*k+a+4*p := by
  by_cases h : c ≤ d
  · have hdelta := growth (p := p) h
    omega
  · omega

/-- These simultaneous restrictions use the same products and frequent
directions as the small-tier certificate. They hold at every positive tier. -/
theorem at_tier_of_cover (strong : StrongerCover) (S : Nat) (hs : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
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
    cover_incidence strong ws cc freq (ExactProducts.spans_outputs p hr hc) hmem nd hf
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
  · have h := same_cover (inc hall hh) (cover_incidence strong ws hall clean (ExactProducts.spans_outputs p hr hc) hh cn cfreq) htouch
    dsimp only [m] at *
    omega

/-- The same per-cover rounding sharpens the reserve for high-rank output
creations in both the cheap operand and the copy-charge bounds. -/
theorem creation_reserve_of_cover (strong : StrongerCover) (S : Nat) (p : Program) {f : Mem} {cf : Nat}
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
    cover_incidence strong ws cc freq (ExactProducts.spans_outputs p hr hc) hmem nd hf
  obtain ⟨cc, hmem, hcost⟩ := CopyCharge.covers S p hr
  obtain ⟨clean, cn, ht, cfreq⟩ := CleanBasis.frequency p hin hr hc
  have hsame := same_cover (inc cc hmem) (cover_incidence strong ws cc clean (ExactProducts.spans_outputs p hr hc) hmem cn cfreq) ht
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

/-- The physical wedge surplus is available on every operand cover and frequency list. -/
theorem stronger : StrongerCover := by
  intro ws cc freq hs hc hn hf hp
  exact FrequentCoverResult.five ws cc freq hs hc hn hf (Or.inr (by omega))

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
        4*ws.length :=
  at_tier_of_cover stronger S hs p hin hr hc

/-- Every broken operand gap consumes a return token in the same Hall budget
as the first cheap appearances and the quadratic-zero ADD/SUB reads. -/
theorem interval_hall_budget (S : Nat) (p : Program) (valid : ValidMatmul4x4 p)
    (cuts : List CheapScan.OperandCut) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    (∀ cut ∈ cuts, (cut.required ++ cut.gaps.map CheapScan.OperandGap.direction).Nodup) →
    (∀ cut ∈ cuts, ∀ x ∈ cut.required, CheapScan.availableAt S m p.ops cut.time x) →
    (∀ cut ∈ cuts, cut.blocked S m p.ops) →
    (∀ cut ∈ cuts, ∀ gap ∈ cut.gaps,
      gap.firstUse < cut.time ∧ cut.time < gap.nextUse ∧
      CheapScan.availableAt S m p.ops gap.firstUse gap.direction ∧
      CheapScan.availableAt S m p.ops gap.nextUse gap.direction) →
    (cuts.flatMap CheapScan.OperandCut.entries).Pairwise
      (fun a b => CheapScan.SeparateGaps a.1 b.1) →
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      32 + 2 * incidence freq.length ws.length + 2 * (cuts.map (CheapScan.OperandCut.deficit S)).sum ≤
        freq.length + 2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
          cancellationReads m p.ops) + 4 * ws.length := by
  intro m ws distinct required blocked ends separate freq nd hf
  obtain ⟨hin, _, _, f, cf, hr, hc⟩ := unpack_valid p valid
  obtain ⟨hall, hh, hcost⟩ := CheapScan.hall_cover_returns S p hr
  obtain ⟨clean, cn, htouch, cfreq⟩ := CleanBasis.frequency p hin hr hc
  have hspan := ExactProducts.spans_outputs p hr hc
  have h := same_cover (cover_incidence stronger ws hall freq hspan hh nd hf)
    (cover_incidence stronger ws hall clean hspan hh cn cfreq) htouch
  have hcuts := CheapScan.cut_deficits_le_returns S m p.ops cuts distinct required blocked ends separate
  dsimp only [m] at *
  omega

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
         traceMulQZero S m p.ops + 32 + S + 4*ws.length) :=
  creation_reserve_of_cover stronger S p hin hr hc

end Matmul4x4.Proofs.NearTierCovers
