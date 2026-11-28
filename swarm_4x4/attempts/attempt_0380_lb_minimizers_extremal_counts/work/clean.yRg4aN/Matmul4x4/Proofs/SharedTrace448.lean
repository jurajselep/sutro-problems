import Matmul4x4.Proofs.HallFrontier448
import Matmul4x4.Proofs.FootprintCuts
import Matmul4x4.Proofs.NearFamilyParity
import Matmul4x4.Proofs.PairedProducerCut

namespace Matmul4x4.Proofs.SharedTrace448

open Classical Matmul4x4.Spec Algebra Pigeonhole FourUse CharacterRows CharacterIntersection

/-- The same clean-basis count works at every memory threshold. -/
theorem hall_all_tiers (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let distinct := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    ∃ clean : Nat,
      480 + 5*clean ≤ 4*distinct + 8*ws.length ∧
      ((ws.length ≤ 38 ∨ 4*ws.length < 152+3*clean+(clean+3)/4) →
        485 + 5*clean ≤ 4*distinct + 8*ws.length) ∧
      ∀ S : Nat,
        let supply := S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops
        32 + 2*distinct + HallInjection.mixed m p.ops ≤
          clean + 2*(supply + cancellationReads m p.ops) ∧
        (HallInjection.mixed m p.ops = 0 → 32 + 2*distinct ≤ clean + 2*supply) := by
  dsimp only
  obtain ⟨hin, _, _, _, _, run, out⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨clean, distinctClean, touch, freq⟩ := CleanBasis.frequency p hin run out
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  obtain ⟨ks, len, cover⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have span := ExactProducts.spans_outputs p run out
  have base := FreshForms.frequent_operand_cover ws ks clean span cover distinctClean freq
  have strong := SmallProductTierCovers.stronger ws ks clean span cover distinctClean freq
  rw [len] at base strong
  refine ⟨clean.length, base, strong, ?_⟩
  intro S
  obtain ⟨cc, hc, budget, pureBudget⟩ := HallInjection.hall_cover S p run
  have hd := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd cc hc
  dsimp only [ws, m] at hd
  constructor
  · try dsimp only at budget touch ⊢
    omega
  · intro noMixed
    have h := pureBudget noMixed
    try dsimp only at h touch ⊢
    omega

/-- Both the arrival exclusion and the parity implication use the same ordered
    product events. The footprint witness splits that very program's operations. -/
theorem same_trace (p : Program) (hv : ValidMatmul4x4 p)
    (rs : List Row) (ks : List LinVec)
    (physical : rs.map (fun r => (r.u,r.v)) =
      collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs)
    (nd : ks.Nodup)
    (card : ks.length = SaturatedLeafRows.distinctCount rs Row.u Row.v)
    (selectedOutputs : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (used : ∀ k ∈ ks, 0 < ContractedEndpointBudget.degree rs k) :
    let m := List.zip p.inputs (symbolicInputs 4)
    (⟨rs.length, ks.length, traceNonMulQZero 0 m p.ops, traceMulQZero 4 m p.ops,
      cancellationReads m p.ops⟩ : HallFrontier448.Row) ∉ HallFrontier448.arrivalRows ∧
    (rs.length = 40 → ks.length = 44 → 2 ≤ ContractedEndpointBudget.C rs ks →
      (AllLeafFailures.high rs ks).length ≠ 0) ∧
    (∀ S a b : Nat, 1 ≤ a → a < b → b ≤ 16 →
      ∃ pre mid tail first second c d,
        p.ops = pre ++ mid ++ tail ∧
        (LoomisWhitney.unwrittenOutIdxs p.outputs (mid ++ tail)).length = a ∧
        (LoomisWhitney.unwrittenOutIdxs p.outputs tail).length = b ∧
        runOps m 0 pre = some (first,c) ∧
        runOps first c mid = some (second,d) ∧
        FootprintCuts.FootprintPairBudget p S pre mid tail first second) := by
  have arrival := HallFrontier448.program_arrival p hv
  dsimp only at arrival ⊢
  rw [← physical, List.length_map, SaturatedLeafRows.distinct_map_pairs, ← card] at arrival
  exact ⟨arrival, NearFamilyParity.family_zero_major_impossible rs ks nd selectedOutputs cover used,
    FootprintCuts.permanent_footprint_pair_budgets p hv⟩

end Matmul4x4.Proofs.SharedTrace448
