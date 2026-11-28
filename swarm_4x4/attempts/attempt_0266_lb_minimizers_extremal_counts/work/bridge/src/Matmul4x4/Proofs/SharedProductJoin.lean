import Matmul4x4.Proofs.ParityComponentBudget
import Matmul4x4.Proofs.RankLossBranch

namespace Matmul4x4.Proofs.SharedProductJoin

open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open TaggedAdjacency EndpointStarBudget GlobalEndpointBudget PhysicalCharacterBudget

/-- Slot simplicity and the loss-sensitive incidence budget use one expansion
    of the ordered exact wedges. -/
theorem simple_budget (p : Program) (hv : ValidMatmul4x4 p)
    (ks : List LinVec) (nd : ks.Nodup)
    (hp : (FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ≤ ks.length)
    (hd : ks.length + 2 * (FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ≤ 122)
    (cover : ∀ w ∈ FourUse.collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, w.1 ∈ ks ∧ w.2 ∈ ks) :
    ∃ rows : List Row,
      rows.map (fun r => (r.u, r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
      (∀ r ∈ rows, r.tag ≠ 0) ∧
      rows.Pairwise (fun a b => ¬ ParityComponentBudget.samePair a b) ∧
      let n := fun f => (active rows f ks).length
      let u := near n
      let loss := fun k => RankLossBranch.chargedLoss (tags rows k)
      480 + 2*(major n).length + u.length + sumList loss ks ≤
        sumList (fun k => cap (tags rows k).length) ks ∧
      ∀ (failed : (f : Fin 16) → List (Fin (active rows f ks).length)),
        (∀ f, (failed f).Nodup) → (∀ f, ∀ i ∈ failed f, MissedLeaf (active rows f ks) f rows i) →
        sumList (fun f => (failed f).length) u ≤
          2*u.length + sumList (fun k => RankLossBranch.capacity (tags rows k) u.length) ks := by
  obtain ⟨rs, he, hselected, hn, hs⟩ :=
    ParityComponentBudget.program_simple_nonzero_tight p hv ks hp hd cover
  have hcover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks := by
    intro r hr
    apply cover (r.u, r.v)
    rw [← he]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  exact ⟨rs, he, hselected, hn, hs, RankLossBranch.physical_slack ks rs nd hselected hcover,
    RankLossBranch.physical_failures ks rs nd hselected hcover⟩

end Matmul4x4.Proofs.SharedProductJoin
