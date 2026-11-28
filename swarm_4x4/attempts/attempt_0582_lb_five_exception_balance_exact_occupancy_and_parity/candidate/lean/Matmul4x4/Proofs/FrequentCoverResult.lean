import Matmul4x4.Proofs.FrequentLeafSurplus
import Matmul4x4.Proofs.LeafSurplusBudget

namespace Matmul4x4.Proofs.FrequentCoverResult
open Pigeonhole Algebra CharacterCount CharacterRows FrequentLeafSurplus
open Classical

private theorem short : ShortEven := by
  intro ts hlen b
  have he := InverseTripleSurplus.hyperplane_even b [ts] (by simpa using hlen)
  simpa only [halfSum, sumList_cons, sumList_nil, Nat.add_zero] using he

/-- The original product list and every cover of all its endpoints satisfy the
five-unit surplus, when each nonzero character must see some degree-one endpoint. -/
theorem five (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks) (nd : freq.Nodup)
    (hf : ∀ k ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = k ∨ w.2 = k))).length)
    (hp : Visible ws.length freq.length) : 485+5*freq.length ≤ 4*ks.length+8*ws.length :=
  frequent_cover_five short InverseTripleSurplus.surplus_five ws ks freq hspan hk nd hf hp

end Matmul4x4.Proofs.FrequentCoverResult
