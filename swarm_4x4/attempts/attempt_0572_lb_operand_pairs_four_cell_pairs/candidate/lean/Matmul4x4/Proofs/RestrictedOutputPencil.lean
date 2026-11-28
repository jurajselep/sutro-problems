import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.RestrictedOutputPencil

open Matmul4x4.Proofs.Pigeonhole

private theorem map_comb {V W : Type} (M : XorMod V) (N : XorMod W)
    (f : V → W) (hzero : f M.zero = N.zero)
    (hadd : ∀ a b, f (M.add a b) = N.add (f a) (f b))
    (gs : List V) (mask : Nat) :
    f (comb M gs mask) = comb N (gs.map f) mask := by
  induction gs generalizing mask with
  | nil => exact hzero
  | cons g gs ih =>
    simp only [List.map_cons, comb]
    split <;> simp [hadd, ih]

/-- If one physical product list spans every output, any additive projection
    annihilating the retained products leaves the entire projected output list
    in the span of the same projected omitted products. -/
theorem projected_pencil {V W : Type} (M : XorMod V) (N : XorMod W)
    (f : V → W) (hzero : f M.zero = N.zero)
    (hadd : ∀ a b, f (M.add a b) = N.add (f a) (f b))
    (retained omitted outputs : List V)
    (hkill : ∀ p ∈ retained, f p = N.zero)
    (hspan : ∀ o ∈ outputs, InSpan M (retained ++ omitted) o) :
    ∀ o ∈ outputs, InSpan N (omitted.map f) (f o) := by
  intro o ho
  obtain ⟨mask, hmask, hm⟩ := hspan o ho
  apply inSpan_mono N ((retained ++ omitted).map f)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hq with hk | hk
    · rw [hkill q hk]
      exact inSpan_zero N _
    · exact inSpan_mem N _ (List.mem_map.mpr ⟨q, hk, rfl⟩)
  · refine ⟨mask, by simpa using hmask, ?_⟩
    rw [← map_comb M N f hzero hadd, hm]

end Matmul4x4.Proofs.RestrictedOutputPencil
