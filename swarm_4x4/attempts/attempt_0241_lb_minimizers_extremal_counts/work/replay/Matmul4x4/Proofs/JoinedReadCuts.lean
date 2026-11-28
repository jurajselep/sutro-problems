import Matmul4x4.Proofs.ExactEndpointHall
import Matmul4x4.Proofs.NestedPivotResidency
import Matmul4x4.Proofs.TaggedCut

namespace Matmul4x4.Proofs.JoinedReadCuts

open Classical
open Matmul4x4.Spec Pigeonhole TierDecomp SpaceTime FourUse Algebra CopyCharge

/-- The same Hall budget pays for the exact endpoint set, clean input touches,
and every charged last-copy loss. -/
theorem exact_endpoint_loss (p : Program) (hv : ValidMatmul4x4 p) (s : Nat) :
    let mem := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact mem p.ops p.outputs
    let directions := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    32 + directions + SmallProductTierCovers.incidence 0 ws.length +
      2 * CheapScan.lossCharges s p ≤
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
  obtain ⟨hall, hallCover, hallCount⟩ := CheapScan.hall_cover_loss s p run
  have hallLen := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd hall hallCover
  change exactCover.length = directions at exactLen
  change directions ≤ hall.length at hallLen
  change 32 ≤ clean.length + traceAddSubQZero mem p.ops at touched
  change 2 * hall.length + traceAddSubQZero mem p.ops + 2 * CheapScan.lossCharges s p ≤
    2 * (s + traceMulQZero s mem p.ops + traceNonMulQZero 0 mem p.ops +
      cancellationReads mem p.ops) at hallCount
  omega

open CutwidthM1 LoomisWhitney NestedPivotResidency

/-- Tagged residuals at the nested cut charge the suffix of the very same
trace whose prefix and live operands are counted in the version budget. -/
theorem nested_residual (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail m c f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      runOps m c (i :: tail) = some (f,cf) ∧
      (let final := permanent (i :: tail) p.outputs
       let need := operands (i :: tail) p.outputs
       final.length + need.length = 35 ∧ instDst i ≤ 25 ∧
       (∀ lo width : Nat, 1 ≤ lo → lo + width ≤ 26 →
         let keep := fun a => decide (lo ≤ a ∧ a < lo + width)
         count keep final + count keep need = width) ∧
       ∀ keep : Nat → Bool,
         count keep (allSrcs pre) + count keep need +
           (if keep (instDst i) then 1 else 0) ≤ count keep (allSrcs p.ops)) ∧
      ∀ (S : Nat) (test : QuadForm → Nat → Bool),
        test qZero = DependencyPaths.portSpace.zero →
        (∀ q r, test (qAdd q r) = DependencyPaths.portSpace.add (test q) (test r)) →
        (∀ d ∈ TaggedCut.carries (i :: tail) p.outputs,
          (d ≤ S ∨ (d ∈ p.outputs ∧ d ∉ (i :: tail).map instDst)) →
            test (TaggedCut.quadAt m d) = DependencyPaths.portSpace.zero) →
        ∀ ws : List (Nat → Bool),
          (∀ x y, x < ws.length → y < ws.length →
            nthDef DependencyPaths.portSpace.zero ws x y = (x == y)) →
          (∀ w ∈ ws,
            InSpan DependencyPaths.portSpace (p.outputs.map (fun d => test (TaggedCut.residual m (i :: tail) d))) w) →
          traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) pre + ws.length ≤
            traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨pre,i,tail,split,_,_,width,dst,fill,charge⟩ := tight_nested_cut p hv budget
  obtain ⟨_,_,_,f,cf,run,_⟩ := unpack_valid p hv
  rw [split] at run
  obtain ⟨m,c,hpre,hpost⟩ := runOps_append pre (i :: tail) run
  refine ⟨pre,i,tail,m,c,f,cf,split,hpre,hpost,⟨width,dst,fill,charge⟩,?_⟩
  intro S test hz ha hfree ws hpiv hw
  have reads := TaggedCut.residual_reads m (i :: tail) p.outputs S hpost test hz ha hfree ws hpiv hw
  rw [split, traceCount_append isQNonZero S pre (i :: tail) hpre hpost]
  omega

end Matmul4x4.Proofs.JoinedReadCuts
