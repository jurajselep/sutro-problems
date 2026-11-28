import Matmul4x4.Proofs.CheapScan
import Matmul4x4.Proofs.StrictIncidence
import Matmul4x4.Proofs.FrequentCoverResult

section
namespace Matmul4x4.Proofs.CheapForms

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- Apply the character incidence inequality to both operand covers supplied
    by the scan for tier `S`, including the slack from repeated operands. -/
theorem cheap_reads (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedges m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      416 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∧
      (418 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∨
       416 + 5 * frequent.length ≤
        2 * (traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + S) + 8 * ws.length) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedges m p.ops p.outputs
  dsimp only
  intro frequent hnd hfreq
  have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hsp := essMulWedges_span_outputs p.ops m f 0 cf p.outputs [] hr hvd
    (fun a _ v hm => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact inSpan_zero quadXorMod [])
  simp only [List.nil_append] at hsp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hspan (i j : Fin 4) : InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j) := by
    let idx := 4 * i.val + j.val
    have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
    rw [← qOfPoly_expected i j]
    exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ (hnth_out idx hidx)
  obtain ⟨full, cheap, hfull, hcheap, hcost, hcharge⟩ := CheapScan.covers S p hr
  have h1 := FreshForms.frequent_operand_cover ws full frequent hspan hfull hnd hfreq
  have h2 := FreshForms.frequent_operand_cover ws cheap frequent hspan hcheap hnd hfreq
  change 480 + 5 * frequent.length ≤ 4 * full.length + 8 * ws.length at h1
  change 480 + 5 * frequent.length ≤ 4 * cheap.length + 8 * ws.length at h2
  change 2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S at hcost
  change (2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length <
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S ∨
    full.length + cheap.length ≤ traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + 32 + S) at hcharge
  dsimp only [ws, m] at h1 h2 hcost hcharge ⊢
  constructor
  · omega
  · rcases hcharge with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The cover of the original product list also covers its backwards-live sublist. -/
theorem cheap_reads_exact (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      416 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∧
      (418 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∨
       416 + 5 * frequent.length ≤
        2 * (traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + S) + 8 * ws.length) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  dsimp only
  intro frequent hnd hfreq
  have hspan := ExactProducts.spans_outputs p hr hc
  have hsub := ExactProducts.sublist p.ops m p.outputs
  have hlen := hsub.length_le
  obtain ⟨full, cheap, hfull, hcheap, hcost, hcharge⟩ := CheapScan.covers S p hr
  have h1 := FreshForms.frequent_operand_cover ws full frequent hspan (fun w hw => hfull w (hsub.subset hw)) hnd hfreq
  have h2 := FreshForms.frequent_operand_cover ws cheap frequent hspan (fun w hw => hcheap w (hsub.subset hw)) hnd hfreq
  change 480 + 5 * frequent.length ≤ 4 * full.length + 8 * ws.length at h1
  change 480 + 5 * frequent.length ≤ 4 * cheap.length + 8 * ws.length at h2
  change 2 * ((collectEssMulWedges m p.ops p.outputs).length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S at hcost
  change (2 * ((collectEssMulWedges m p.ops p.outputs).length + (buildCreations m [] p.ops).length) + full.length + cheap.length <
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S ∨
    full.length + cheap.length ≤ traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + 32 + S) at hcharge
  dsimp only [ws, m] at h1 h2 hcost hcharge hlen ⊢
  constructor
  · omega
  · rcases hcharge with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Matmul4x4.Proofs.CheapForms
end

section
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
end

section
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
end

section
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
end

section
namespace Matmul4x4.Proofs.MixedSupply

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical
open Matmul4x4.Proofs.CopyCharge

private def Known (pick : Nat → Prop) (ks : List LinVec) (mem : Mem) :=
  ∀ a v, pick a → memGet mem a = some v → isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks

private theorem write {pick : Nat → Prop} {ks ks' : List LinVec} {mem : Mem} {d : Nat} {v : Poly}
    (hk : Known pick ks mem) (hsub : ks ⊆ ks')
    (hw : isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks') : Known pick ks' (memSet mem d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst he
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact hw hz hl
  · rw [memGet_memSet_ne _ _ he] at hm
    exact hsub (hk _ _ ha hm hz hl)

private def recordCheap (S d : Nat) (v : Poly) (cheap : List LinVec) :=
  if 0 < d ∧ d ≤ S then lOfPoly v :: cheap else cheap

private theorem recordCheap_subset (S d : Nat) (v : Poly) (cheap : List LinVec) :
    cheap ⊆ recordCheap S d v cheap := by
  intro x hx
  unfold recordCheap
  split
  · exact List.Mem.tail _ hx
  · exact hx

private theorem recordCheap_length (S d : Nat) (v : Poly) (cheap : List LinVec) :
    (recordCheap S d v cheap).length ≤ cheap.length + 1 := by
  unfold recordCheap
  split <;> simp

private theorem write_cheap {S d : Nat} {m : Mem} {v : Poly} {cheap : List LinVec}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m) :
    Known (fun a => 0 < a ∧ a ≤ S) (recordCheap S d v cheap) (memSet m d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    simp [recordCheap, ha]
  · rw [memGet_memSet_ne _ _ he] at hm
    exact recordCheap_subset S d v cheap (hk a w ha hm hz hl)

private theorem zero_wedge (v : LinVec) : wedge vZero v = qZero ∧ wedge v vZero = qZero := by
  constructor <;> funext a b <;> simp [wedge, qZero, vZero, bxor]

private def outside (S a : Nat) (v : Poly) : List LinVec :=
  if S < a then [lOfPoly v] else []

private theorem operand_mem {S a : Nat} {v : Poly} {ks : List LinVec} {m : Mem}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) ks m) (hpos : 0 < a) (hm : memGet m a = some v)
    (hz : isQZero v) (hl : lOfPoly v ≠ vZero) : lOfPoly v ∈ outside S a v ∨ lOfPoly v ∈ ks := by
  by_cases h : S < a
  · exact Or.inl (by simp [outside, h])
  · exact Or.inr (hk _ _ ⟨hpos, by omega⟩ hm hz hl)

private theorem outside_cost {S s t : Nat} {v w : Poly} {m : Mem}
    (hs : memGet m s = some v) (ht : memGet m t = some w) (hz : isQZero v) (hw : isQZero w) :
    (outside S s v).length + (outside S t w).length = readPredCount isQZero S m [s,t] := by
  by_cases h₁ : S < s <;> by_cases h₂ : S < t <;>
    simp [outside, readPredCount, sumList, hs, ht, hz, hw, h₁, h₂, b2n]


private theorem write_prop {P : Poly → Prop} {m : Mem} {d : Nat} {v : Poly}
    (h : ∀ a w, memGet m a = some w → P w) (hv : P v) :
    ∀ a w, memGet (memSet m d v) a = some w → P w := by
  intro a w hw
  by_cases e : a = d
  · subst a
    rw [memGet_memSet_eq] at hw
    cases Option.some.inj hw
    exact hv
  · rw [memGet_memSet_ne _ _ e] at hw
    exact h _ _ hw

private theorem qadd_zero (x : QuadForm) : qAdd x qZero = x := by
  funext a b; exact bxor_false (x a b)

private theorem zero_qadd (x : QuadForm) : qAdd qZero x = x := by
  funext a b; exact false_bxor (x a b)

private theorem read_pair_zero {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hv : memGet m s = some v) (hw : memGet m t = some w)
    (hzv : isQZero v) (hzw : isQZero w) :
    readPredCount isQZero 0 m [s,t] = 2 := by
  simp [readPredCount, sumList, hv, hw, hs, ht, hzv, hzw, b2n]

private theorem pairPayment {m : Mem} {s t : Nat} {v w z : Poly}
    (hs : 0 < s) (ht : 0 < t) (hm : memGet m s = some v) (hn : memGet m t = some w)
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hz : isQZero z) (hne : lOfPoly z ≠ vZero) :
    2 ≤ readPredCount isQZero 0 m [s,t] + 2 * readPredCount isQNonZero 1 m [s,t] := by
  by_cases hv : isQZero v
  · have hw : isQZero w := by
      unfold isQZero at *
      simpa [hv, zero_qadd] using hq.symm.trans hz
    rw [read_pair_zero hs ht hm hn hv hw]
    omega
  · have hw : ¬ isQZero w := by
      intro hw
      apply hv
      change qOfPoly v = qZero
      simpa [show qOfPoly w = qZero from hw, qadd_zero] using hq.symm.trans hz
    have hd : s ≠ t := by
      intro h
      subst t
      rw [hm] at hn
      cases Option.some.inj hn
      apply hne
      rw [hl]
      funext u
      exact bxor_self _
    have hgt : s > 1 ∨ t > 1 := by omega
    simp only [readPredCount, sumList_cons, sumList_nil, hm, hn, Nat.add_zero]
    rcases hgt with h | h
    · rw [b2n_decide_pos (show s > 1 ∧ isQNonZero v from ⟨h,hv⟩)]
      omega
    · rw [b2n_decide_pos (show t > 1 ∧ isQNonZero w from ⟨h,hw⟩)]
      omega


/-- One pure source and one quadratic source consume a linear read without
making a new linear direction available. -/
noncomputable def mixed : Mem → List Inst → Nat
  | _, [] => 0
  | m, i :: rest =>
    (if isAddSub i then if readPredCount isQZero 0 m (instSrcs i) = 1 then 1 else 0 else 0) +
      match stepInst m 0 i with
      | some (m', _) => mixed m' rest
      | none => 0

private theorem charge_le (r : Nat) : (if r = 1 then 1 else 0) ≤ r := by
  split <;> omega

private theorem source_count {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hm : memGet m s = some v) (hn : memGet m t = some w) :
    readPredCount isQZero 0 m [s,t] =
      (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) := by
  by_cases hv : isQZero v <;> by_cases hw : isQZero w <;>
    simp [readPredCount, sumList, hm, hn, hs, ht, hv, hw, b2n]

private theorem linear_no_mix {v w z : Poly}
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w)) (hz : isQZero z) :
    (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) ≠ (1 : Nat) := by
  by_cases hv : isQZero v <;> by_cases hw : isQZero w
  · simp [hv,hw]
  · exact False.elim (hw (by simpa [isQZero, show qOfPoly v = qZero from hv, zero_qadd] using hq.symm.trans hz))
  · exact False.elim (hv (by simpa [isQZero, show qOfPoly w = qZero from hw, qadd_zero] using hq.symm.trans hz))
  · simp [hv,hw]


/-- Only an ADD/SUB with exactly one pure source injects a direction. -/
private noncomputable def injection (m : Mem) (i : Inst) : List LinVec :=
  match i with
  | .add _ s t | .sub _ s t =>
    match memGet m s, memGet m t with
    | some u, some v =>
      if isQZero u then (if isQZero v then [] else [lOfPoly u])
      else (if isQZero v then [lOfPoly v] else [])
    | _, _ => []
  | _ => []

private noncomputable def injections : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest => injection m i ++
    match stepInst m 0 i with
    | some (m', _) => injections m' rest
    | none => []

private def QuadSpan (gs : List LinVec) (m : Mem) :=
  ∀ a v, memGet m a = some v → ¬ isQZero v → InSpan linXorMod gs (lOfPoly v)

private def candidates (gs : List LinVec) : List LinVec :=
  List.ofFn fun i : Fin (pow2 gs.length - 1) => comb linXorMod gs (i.val+1)

private theorem in_candidates {gs : List LinVec} {x : LinVec}
    (hs : InSpan linXorMod gs x) (hn : x ≠ vZero) : x ∈ candidates gs := by
  obtain ⟨mask, hmask, rfl⟩ := hs
  have hp : mask ≠ 0 := by
    intro h
    subst mask
    exact hn (comb_zero _ _)
  exact List.mem_ofFn.mpr ⟨⟨mask-1, by omega⟩, by
    change comb linXorMod gs (mask-1+1) = comb linXorMod gs mask
    rw [show mask-1+1 = mask by omega]⟩

private theorem injections_length (m : Mem) (ops : List Inst)
    {c cf : Nat} {f : Mem} (hr : runOps m c ops = some (f,cf)) :
    (injections m ops).length = mixed m ops := by
  induction ops generalizing m c with
  | nil => rfl
  | cons i rest ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have tail := ih m' hr
      have hsrc := (stepInst_srcs_pos hs).2
      cases i with
      | copy | mul => simp [mixed, injections, injection, isAddSub, hs0, tail]
      | add d s t | sub d s t =>
        obtain ⟨u,v,hu,hv,_⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        have hreads := source_count (hsrc s (by simp [instSrcs])).1
          (hsrc t (by simp [instSrcs])).1 hu hv
        by_cases hqu : isQZero u <;> by_cases hqv : isQZero v <;>
          simp [mixed, injections, injection, isAddSub, hs0, tail, hu, hv, instSrcs, hreads, hqu, hqv] <;> omega

private theorem qspan_add {gs : List LinVec} {m : Mem} {s t : Nat} {u v z : Poly}
    (hspan : QuadSpan gs m) (hu : memGet m s = some u) (hv : memGet m t = some v)
    (hq : qOfPoly z = qAdd (qOfPoly u) (qOfPoly v))
    (hl : lOfPoly z = vAdd (lOfPoly u) (lOfPoly v))
    (hi : (isQZero u → ¬ isQZero v → lOfPoly u ∈ gs) ∧
      (¬ isQZero u → isQZero v → lOfPoly v ∈ gs))
    (hn : ¬ isQZero z) : InSpan linXorMod gs (lOfPoly z) := by
  rw [hl]
  apply inSpan_add linXorMod gs
  · by_cases h : isQZero u
    · apply inSpan_mem linXorMod gs (hi.1 h ?_)
      intro h'
      apply hn
      simpa [isQZero, show qOfPoly u = qZero from h, show qOfPoly v = qZero from h', qadd_zero] using hq
    · exact hspan _ _ hu h
  · by_cases h : isQZero v
    · apply inSpan_mem linXorMod gs (hi.2 ?_ h)
      intro h'
      apply hn
      simpa [isQZero, show qOfPoly u = qZero from h', show qOfPoly v = qZero from h, qadd_zero] using hq
    · exact hspan _ _ hv h

private theorem hallScan (S : Nat) (ops : List Inst) (gs : List LinVec) (useMasks : Bool) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      (useMasks = true → candidates gs ⊆ cheap) → QuadSpan gs m → injections m ops ⊆ gs →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        2 * cc.length + traceAddSubQZero m ops + mixed m ops ≤
          2 * (cheap.length + traceMulQZero S m ops + traceNonMulQZero 0 m ops +
            (if useMasks then 0 else cancellationReads m ops)) := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _ _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixed]⟩
  | cons inst rest ih =>
    intro m f c cf out cheap hr hvd hc hcan hspan hgs
    unfold runOps at hr
    cases hs : stepInst m c inst with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hsrc := (stepInst_srcs_pos hs).2
      have hinj : injection m inst ⊆ gs := by
        intro x hx
        exact hgs (by simpa only [injections, hs0] using List.mem_append_left (injections m' rest) hx)
      have htail : injections m' rest ⊆ gs := by
        intro x hx
        exact hgs (by simpa only [injections, hs0] using List.mem_append_right (injection m inst) hx)
      cases inst with
      | copy d s =>
        have hpos : 0 < s := (hsrc s (by simp [instSrcs])).1
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs
        have hspan' : QuadSpan gs (memSet m d v) := write_prop hspan (hspan _ _ hm)
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixed, isAddSub,
          isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : S < s ∧ isQZero v ∧ lOfPoly v ≠ vZero
        · have hsub := recordCheap_subset S d v cheap
          obtain ⟨cc, hcc, hmem, hcost⟩ :=
            ih out _ hr hvd' (write_cheap (d := d) (v := v) hc) (fun h => (hcan h).trans hsub) hspan' htail
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, hpos, b2n]
          exact ⟨cc, hsub.trans hcc, hmem, by cases useMasks <;> simp at hcost ⊢ <;> omega⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hsub, hmem, hcost⟩ := ih out _ hr hvd' hc' hcan hspan' htail
          exact ⟨cc, hsub, hmem, by cases useMasks <;> simp at hcost ⊢ <;> omega⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        have hspan' : QuadSpan gs (memSet m d p) := write_prop hspan (fun _ => by
          rw [hl]
          exact inSpan_zero linXorMod gs)
        obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out _ hr hvd' hc' hcan hspan' htail
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixed, isAddSub,
          isMulInst, Bool.false_eq_true, ite_false, hs0, hm1, hm2, memGet_memSet_eq, ite_true, Nat.zero_add]
        split
        · rename_i he
          have hn := (of_decide_eq_true he).2
          have hw : wedge (lOfPoly v1) (lOfPoly v2) ≠ qZero := hq ▸ hn
          obtain ⟨hq1,hq2⟩ := hq0 hn
          have hl1 : lOfPoly v1 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).1)
          have hl2 : lOfPoly v2 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).2)
          let extra := outside S s v1 ++ outside S t v2
          have hx : extra.length = readPredCount isQZero S m (instSrcs (.mul d s t)) := by
            rw [show extra.length = _ from List.length_append]; exact outside_cost hm1 hm2 hq1 hq2
          have hold : cc ⊆ extra ++ cc := fun _ h => List.mem_append_right _ h
          have h1 : lOfPoly v1 ∈ extra ++ cc := by
            rcases operand_mem hc hspos hm1 hq1 hl1 with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact hold (hcsub h)
          have h2 : lOfPoly v2 ∈ extra ++ cc := by
            rcases operand_mem hc htpos hm2 hq2 hl2 with h | h
            · exact List.mem_append_left _ (List.mem_append_right _ h)
            · exact hold (hcsub h)
          refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
          · cases useMasks <;> simp [List.length_append] at hcost ⊢ <;> omega
        · exact ⟨cc, hcsub, hmem, by cases useMasks <;> simp at hcost ⊢ <;> omega⟩
      | add d s t | sub d s t =>
        have hp := (hsrc s (by simp [instSrcs])).1
        have ht := (hsrc t (by simp [instSrcs])).1
        obtain ⟨u,v,hu,hv,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        first
        | let z := polyAdd u v
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        | let z := polySub u v
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        have hq : qOfPoly z = qAdd (qOfPoly u) (qOfPoly v) := by
          first | exact qOfPoly_polyAdd u v | exact qOfPoly_polySub u v
        have hl : lOfPoly z = vAdd (lOfPoly u) (lOfPoly v) := by
          first | exact lOfPoly_polyAdd u v | exact lOfPoly_polySub u v
        change ∀ a p, memGet (memSet m d z) a = some p → ValidDeg p at hvd'
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          traceAddSubQZero, mixed, isAddSub, isMulInst, hs0,
          Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
        first
        | rw [show instSrcs (.add d s t) = [s,t] from rfl]
        | rw [show instSrcs (.sub d s t) = [s,t] from rfl]
        have hreads := source_count hp ht hu hv
        have hcharge := charge_le (readPredCount isQZero 0 m [s,t])
        have hinject : (isQZero u → ¬ isQZero v → lOfPoly u ∈ gs) ∧
            (¬ isQZero u → isQZero v → lOfPoly v ∈ gs) := by
          constructor
          · intro hqu hqv
            apply hinj
            simp [injection, hu, hv, hqu, hqv]
          · intro hqu hqv
            apply hinj
            simp [injection, hu, hv, hqu, hqv]
        have hspan' : QuadSpan gs (memSet m d z) :=
          write_prop hspan (qspan_add hspan hu hv hq hl hinject)
        by_cases hz : isQZero z ∧ lOfPoly z ≠ vZero
        · have hno := hreads ▸ linear_no_mix hq hz.1
          simp only [ite_eq_right hno, Nat.zero_add]
          by_cases hqu : isQZero u
          · have hqv : isQZero v := by
              apply Classical.byContradiction
              intro h
              exact hno (by simp [hreads, hqu, h])
            have htwo := read_pair_zero hp ht hu hv hqu hqv
            have hsub := recordCheap_subset S d z cheap
            have hlen := recordCheap_length S d z cheap
            obtain ⟨cc, hcc, hmem, hcost⟩ :=
              ih out _ hr hvd' (write_cheap (d := d) (v := z) hc) (fun h => (hcan h).trans hsub) hspan' htail
            refine ⟨cc, hsub.trans hcc, hmem, ?_⟩
            dsimp only [z] at hcost hlen
            cases useMasks <;> simp at hcost ⊢ <;> omega
          · have hqv : ¬ isQZero v := by
              intro h
              exact hno (by simp [hreads, hqu, h])
            cases hmasks : useMasks
            · have hpay := pairPayment hp ht hu hv hq hl hz.1 hz.2
              have hzero : readPredCount isQZero 0 m [s,t] = 0 := by simp [hreads,hqu,hqv]
              have hsub := recordCheap_subset S d z cheap
              have hlen := recordCheap_length S d z cheap
              obtain ⟨cc, hcc, hmem, hcost⟩ :=
                ih out _ hr hvd' (write_cheap (d := d) (v := z) hc)
                  (fun h => (hcan h).trans hsub) hspan' htail
              refine ⟨cc, hsub.trans hcc, hmem, ?_⟩
              dsimp only [z] at hz hcost hlen
              simp [hmasks] at hcost
              simp [memGet_memSet_eq, hz.1]
              omega
            · have hknown : lOfPoly z ∈ cheap := hcan hmasks (in_candidates
                (hl ▸ inSpan_add linXorMod gs (hspan _ _ hu hqu) (hspan _ _ hv hqv)) hz.2)
              have hc' := write hc (ks' := cheap) (d := d) (v := z)
                (fun _ h => h) (fun _ _ => hknown)
              obtain ⟨cc, hcc, hmem, hcost⟩ := ih out _ hr hvd' hc' hcan hspan' htail
              refine ⟨cc, hcc, hmem, ?_⟩
              dsimp only [z] at hcost
              simp [hmasks] at hcost ⊢
              omega
        · have hc' := write hc (ks' := cheap) (d := d) (v := z) (fun _ h => h)
            (fun hq hl => False.elim (hz ⟨hq,hl⟩))
          obtain ⟨cc,hsub,hmem,hcost⟩ := ih out _ hr hvd' hc' hcan hspan' htail
          refine ⟨cc,hsub,hmem,?_⟩
          dsimp only [z] at hcost
          cases useMasks <;> simp at hcost ⊢ <;> (try split) <;> omega

private theorem pow2_eq_pow (n : Nat) : pow2 n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow2_succ, ih, Nat.pow_succ, Nat.mul_comm]

/-- A trace admits a four-cell cover with one cancellation token per nonempty
binary mask of its mixed-source injections. The multiplicity of quadratic
cancellation events does not enter this bound. -/
theorem hall_cover (S : Nat) (p : Program) (useMasks : Bool) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops + mixed m p.ops ≤
        2 * (S + traceMulQZero S m p.ops +
          traceNonMulQZero 0 m p.ops +
            (if useMasks then 2^(mixed m p.ops) - 1 else cancellationReads m p.ops)) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let gs := injections m p.ops
  let initial := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  let cheap := initial ++ (if useMasks then candidates gs else [])
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by
      rw [show a-1+1 = a by omega, hm]; rfl⟩
  have hspan : QuadSpan gs m := fun a v hm hn =>
    False.elim (hn (initMem_validDeg_and_qZero p.inputs a v hm).2)
  obtain ⟨cc, _, hmem, hcost⟩ := hallScan S p.ops gs useMasks p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
    (fun h _ hx => List.mem_append_right _ (by simpa only [h, ite_true] using hx)) hspan (fun _ h => h)
  have hlen : cheap.length = S + (if useMasks then 2^(mixed m p.ops) - 1 else 0) := by
    cases useMasks <;>
      simp [cheap, initial, gs, List.length_append, List.length_map, List.length_range,
      candidates, List.length_ofFn, injections_length m p.ops hr, pow2_eq_pow]
  refine ⟨cc, hmem, ?_⟩
  rw [hlen] at hcost
  dsimp only [m] at hcost ⊢
  cases useMasks <;> simp at hcost ⊢ <;> omega

/-- The same clean basis witnesses the frequency and supply constraints. -/
theorem program_budget (S : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let N := S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops
    ∃ clean : Nat,
      480 + 5*clean ≤ 4*D+8*ws.length ∧
      ((ws.length ≤ 38 ∨ 4*ws.length < 152+3*clean+(clean+3)/4) →
        485+5*clean ≤ 4*D+8*ws.length) ∧
      32+2*D+mixed m p.ops ≤ clean+2*(N+(2^(mixed m p.ops)-1)) ∧
      32+2*D+mixed m p.ops ≤ clean+2*(N+cancellationReads m p.ops) := by
  obtain ⟨hin, _, _, _, _, hr, hc⟩ := unpack_valid p hv
  obtain ⟨cc, hcover, hbudget⟩ := hall_cover S p true hr
  obtain ⟨raw, hrawcover, hrawbudget⟩ := hall_cover S p false hr
  obtain ⟨clean, hnd, htouch, hfreq⟩ := CleanBasis.frequency p hin hr hc
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  obtain ⟨ks, hlen, hks⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hspan := ExactProducts.spans_outputs p hr hc
  have hbase := FreshForms.frequent_operand_cover ws ks clean hspan hks hnd hfreq
  have hstrong := SmallProductTierCovers.stronger ws ks clean hspan hks hnd hfreq
  have hD := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd cc hcover
  have hDr := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd raw hrawcover
  dsimp only [ws] at hlen hbase hstrong hD hDr
  rw [hlen] at hbase hstrong
  refine ⟨clean.length, hbase, hstrong, ?_, ?_⟩
  · simp only [ite_true] at hbudget
    try dsimp only at hbudget htouch ⊢
    omega
  · simp only [Bool.false_eq_true, ite_false] at hrawbudget
    try dsimp only at hrawbudget htouch ⊢
    omega

end Matmul4x4.Proofs.MixedSupply
end
