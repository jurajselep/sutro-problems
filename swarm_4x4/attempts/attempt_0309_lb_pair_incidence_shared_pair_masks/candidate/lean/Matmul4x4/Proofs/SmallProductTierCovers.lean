import Matmul4x4.Proofs.NearTierCovers

namespace Matmul4x4.Proofs.SmallProductTierCovers

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- The field-character surplus is applied to each frequency set on the same physical wedges. -/
def StrongerCover : Prop := ∀ (ws : List (LinVec × LinVec)) (cc freq : List LinVec),
  (∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) →
  (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) → freq.Nodup →
  (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
  (ws.length ≤ 38 ∨ 4*ws.length < 152+3*freq.length+(freq.length+3)/4) →
  485+5*freq.length ≤ 4*cc.length+8*ws.length

/-- The five-unit cover surplus applies whenever there are at most 38 products
or the frequent directions force the shared endpoint count below 32. -/
def incidence (c products : Nat) : Nat :=
  max (StrictTierCovers.incidence c products)
    (if products ≤ 38 ∨ 4*products < 152+3*c+(c+3)/4 then 122+c+c/4 else 0)

/-- This branch covers the tight 38-product, zero-frequency case. -/
theorem small_product_floor (c products : Nat) (hp : products ≤ 38) :
    122+c+c/4 ≤ incidence c products := by
  unfold incidence
  rw [ite_eq_left (Or.inl hp)]
  exact Nat.le_max_right _ _

/-- The strengthened program floor exceeds the earlier certified floor by
one exactly at the zero-frequency, 38-product boundary. -/
theorem frozen_comparison (c products : Nat) :
    incidence c products =
      NearTierCovers.incidence c products + (if c = 0 ∧ products = 38 then 1 else 0) := by
  by_cases threshold : 4*products < 152+3*c+(c+3)/4
  · have old : ¬(c = 0 ∧ products = 38) := by omega
    simp [incidence, NearTierCovers.incidence, threshold, old]
  · by_cases small : products ≤ 38
    · have h0 : c = 0 := by omega
      have h38 : products = 38 := by omega
      subst c; subst products; decide
    · have old : ¬(c = 0 ∧ products = 38) := by omega
      simp [incidence, NearTierCovers.incidence, threshold, small, old]

/-- The increase in the joint floor pays for each additional frequent direction. -/
theorem growth {c d p : Nat} (h : c ≤ d) : incidence c p + d ≤ incidence d p + c := by
  have hs : StrictTierCovers.incidence c p + d ≤ StrictTierCovers.incidence d p + c := by
    unfold StrictTierCovers.incidence
    by_cases hp : p < 40 <;> simp [hp] <;> omega
  unfold incidence
  by_cases hc : p ≤ 38 ∨ 4*p < 152+3*c+(c+3)/4
  · have hd : p ≤ 38 ∨ 4*p < 152+3*d+(d+3)/4 := by omega
    simp only [ite_eq_left hc, ite_eq_left hd]
    omega
  · simp only [ite_eq_right hc, Nat.max_zero]
    have hm := Nat.le_max_left (StrictTierCovers.incidence d p)
      (if p ≤ 38 ∨ 4*p < 152+3*d+(d+3)/4 then 122+d+d/4 else 0)
    omega

theorem cover_incidence (strong : StrongerCover)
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
  apply FrequentCoverResult.five ws cc freq hs hc hn hf
  rcases hp with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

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

end Matmul4x4.Proofs.SmallProductTierCovers
