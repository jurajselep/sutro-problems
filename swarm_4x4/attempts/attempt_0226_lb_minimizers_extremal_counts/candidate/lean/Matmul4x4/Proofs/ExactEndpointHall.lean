import Matmul4x4.Proofs.SmallProductTierCovers
import Matmul4x4.Proofs.SaturatedLeafRows
import Matmul4x4.Proofs.ResidentCut

namespace Matmul4x4.Proofs.ExactEndpointHall

open Classical
open Matmul4x4.Spec Pigeonhole TierDecomp SpaceTime FourUse Algebra CopyCharge

/-- Apply the clean-input bound to the exact endpoint set. The Hall supply is
charged for every distinct endpoint, including directions above the incidence floor. -/
theorem charge (p : Program) (hv : ValidMatmul4x4 p) (s : Nat) :
    let mem := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact mem p.ops p.outputs
    let directions := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    32 + directions + SmallProductTierCovers.incidence 0 ws.length ≤
      2 * (s + traceMulQZero s mem p.ops + traceNonMulQZero 0 mem p.ops +
        cancellationReads mem p.ops) + 2 * ws.length := by
  classical
  intro mem ws directions
  obtain ⟨hlen, _, _, f, cf, run, col⟩ := unpack_valid p hv
  obtain ⟨clean, nd, touched, freq⟩ := CleanBasis.frequency p hlen run col
  obtain ⟨exactCover, exactLen, covers⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have incidence := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger
    ws exactCover clean (ExactProducts.spans_outputs p run col) covers nd freq
  have growth := SmallProductTierCovers.growth (p := ws.length) (Nat.zero_le clean.length)
  obtain ⟨hall, hallCover, hallCount⟩ := CheapScan.hall_cover s p run
  have hallLen := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd hall hallCover
  change exactCover.length = directions at exactLen
  change directions ≤ hall.length at hallLen
  change 32 ≤ clean.length + traceAddSubQZero mem p.ops at touched
  change 2 * hall.length + traceAddSubQZero mem p.ops ≤
    2 * (s + traceMulQZero s mem p.ops + traceNonMulQZero 0 mem p.ops +
      cancellationReads mem p.ops) at hallCount
  omega

/-- Both 36-product, 51-direction signatures have nine-tier supply sum 88.
The exact-endpoint Hall bound requires at least 89 if every input is touched. -/
theorem excludes_36_51 (p : Program) (hv : ValidMatmul4x4 p) :
    let mem := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact mem p.ops p.outputs
    let n0 := traceNonMulQZero 0 mem p.ops
    let r9 := opsReadsAbove 9 p + exitReadsAbove 9 p
    let d := cancellationReads mem p.ops
    ws.length = 36 → SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd = 51 →
    (p.inputs.filter (fun a => decide (traceNonMulQZHits a mem p.ops = 0))).length = 0 →
    89 ≤ n0 + r9 + d := by
  classical
  intro mem ws n0 r9 d hprod hdirs hz
  obtain ⟨hlen, pos, nd, f, cf, run, col⟩ := unpack_valid p hv
  obtain ⟨miss, _, count, touched, _⟩ :=
    UntouchedRank.missed_directions_exact_with_length p hlen pos nd run col
  have hn := touched 9
  rw [count, hz] at hn
  have hs := opsReadsAbove_eq_two_split 9 p.ops run
  rw [traceQZero_eq_nonMul_add_mul] at hs
  have spill := ResidentCut.exit_or_spill_at 9 (by decide) p run col
  have hall := charge p hv 9
  change 32 + SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd +
      SmallProductTierCovers.incidence 0 ws.length ≤
    2 * (9 + traceMulQZero 9 mem p.ops + n0 + d) + 2 * ws.length at hall
  rw [hprod, hdirs, show SmallProductTierCovers.incidence 0 36 = 122 by decide] at hall
  dsimp only [mem] at hall
  dsimp only [r9]
  unfold opsReadsAbove
  omega

end Matmul4x4.Proofs.ExactEndpointHall
#print axioms Matmul4x4.Proofs.ExactEndpointHall.excludes_36_51
