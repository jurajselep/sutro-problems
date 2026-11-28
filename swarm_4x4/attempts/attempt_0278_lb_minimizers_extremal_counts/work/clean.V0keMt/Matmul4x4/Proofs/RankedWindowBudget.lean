import Matmul4x4.Proofs.ProductWindowSpill
import Matmul4x4.Proofs.SharedRankSlack

namespace Matmul4x4.Proofs.RankedWindowBudget

open Matmul4x4.Spec Algebra SpaceTime FourUse TierDecomp CheapScan CopyCharge
open ProductWindowSpill

/-- The high-rank read forced by a full tier cannot pay for an essential
product spill. The Hall token and read counts all come from this program. -/
theorem full_tier_window_budget (S : Nat) (tier : 1 ≤ S ∧ S ≤ 16)
    (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove S p = 16 - S) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let q := traceCount isQNonZero S m p.ops
    ∀ (xs : List LinVec) (count : Nat), q ≤ 2 → xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      ProductWindows S p.outputs [] m 0 p.ops count →
      2 * (xs.length + count + 1) + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
          cancellationReads m p.ops + q) := by
  intro m q xs count hq hnd hxs hw
  have hhigh := ResidentCut.full_tier_has_high_read S tier p hv he hq
  have hsplit := trace_rank_split S m p.ops
  have hbudget := valid_program_window_budget S p hv xs count hnd hxs hw
  dsimp only [m, q] at *
  omega

/-- The same charge holds for overlapping windows at zero Hall slack. -/
theorem full_tier_saturated_budget (S : Nat) (tier : 1 ≤ S ∧ S ≤ 16)
    (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove S p = 16 - S) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let q := traceCount isQNonZero S m p.ops
    ∀ (xs : List LinVec), q ≤ 2 → xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
        cancellationReads m p.ops) ≤ 2 * xs.length + traceAddSubQZero m p.ops →
      pressuredProducts S [] m p.ops p.outputs + 1 ≤ q := by
  intro m q xs hq hnd hxs hsat
  have hhigh := ResidentCut.full_tier_has_high_read S tier p hv he hq
  have hsplit := trace_rank_split S m p.ops
  have hbudget := valid_program_saturated_budget S p hv xs hnd hxs hsat
  dsimp only [m, q] at *
  omega

open CharacterRows CharacterIntersection TaggedAdjacency

/-- The exact collector in the window ledger is also the ordered edge list
of the simple tagged graph in the tight 38-by-46 family. -/
theorem tight_graph_window_budget (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let q := traceCount isQNonZero 4 m p.ops
    ∀ (xs : List LinVec), xs.length = 46 → ws.length = 38 → xs.Nodup →
      (∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) →
      (∀ x ∈ xs, ∃ w ∈ ws, x = w.1 ∨ x = w.2) →
      q ≤ 2 →
      ∃ rows : List Row,
        rows.map (fun r => (r.u, r.v)) = ws ∧
        (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
        (∀ r ∈ rows, r.tag ≠ 0) ∧ rows.Pairwise (fun a b => ¬ samePair a b) ∧
        ∀ n, ProductWindows 4 p.outputs [] m 0 p.ops n →
          2 * (47 + n) + traceAddSubQZero m p.ops ≤
            2 * (4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
              cancellationReads m p.ops + q) := by
  intro m ws q xs hx hp hnd hcover hused hq
  obtain ⟨rows, hpairs, hselected, htags, hsimple⟩ :=
    SharedRankSlack.program_simple_nonzero_38_46 p hv xs hx hp hcover
  refine ⟨rows, hpairs, hselected, htags, hsimple, ?_⟩
  intro n hw
  have h := full_tier_window_budget 4 (by decide) p hv he xs n hq hnd hused hw
  omega

end Matmul4x4.Proofs.RankedWindowBudget
