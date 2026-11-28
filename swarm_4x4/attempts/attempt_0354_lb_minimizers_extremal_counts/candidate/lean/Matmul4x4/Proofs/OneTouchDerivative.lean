import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.OneTouchDerivative

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp

/-- The contraction by one original coordinate of an output-live product. -/
noncomputable def partners (p : Program) (u : Fin 32) : List LinVec :=
  ((collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).filter (hasU u)).map
    (fun uv => iota (wedge uv.1 uv.2) u)

/-- Any generating list for the live partners of an input has at least four entries.
This applies to repeated or dependent partners, and to any larger span certifying them. -/
theorem generators_ge_four (p : Program) (hv : ValidMatmul4x4 p) (u : Fin 32)
    (gs : List LinVec) (hg : ∀ v ∈ partners p u, InSpan linXorMod gs v) :
    4 ≤ gs.length := by
  obtain ⟨_, _, _, m, c, hr, hc⟩ := unpack_valid p hv
  have houtput (i j : Fin 4) : InSpan linXorMod gs (iota (cOut i j) u) := by
    obtain ⟨mask, _, hm⟩ := Matmul4x4.Proofs.ExactProducts.spans_outputs p hr hc i j
    rw [← hm]
    exact inSpan_mono linXorMod (partners p u) hg (iota_comb_inSpan_filtered u _ mask)
  have hpivots : ∀ v ∈ vs4 u, InSpan linXorMod gs v := by
    intro v hv
    unfold vs4 at hv
    by_cases hu : u.val < 16
    · rw [dite_eq_left hu, List.mem_map] at hv
      obtain ⟨j, _, rfl⟩ := hv
      exact houtput ⟨u.val / 4, by omega⟩ j
    · rw [dite_eq_right hu, List.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact houtput i ⟨(u.val - 16) % 4, by omega⟩
  have h := pivots_le_length linXorMod gs (vs4 u) (eval4 u)
    (eval4_zero u) (eval4_add u)
    (fun s t hs ht => eval4_vs4_pivots u (by rwa [vs4_len] at hs) (by rwa [vs4_len] at ht))
    hpivots
  simpa only [vs4_len] using h

end Matmul4x4.Proofs.OneTouchDerivative
