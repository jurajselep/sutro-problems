import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.SharedOutputTags

open Matmul4x4.Proofs.Pigeonhole

private def dropBits : Nat → Nat → Nat
  | 0, mask => mask
  | n + 1, mask => dropBits n (mask / 2)

private theorem dropBits_lt (n m mask : Nat) (h : mask < pow2 (n + m)) :
    dropBits n mask < pow2 m := by
  induction n generalizing mask with
  | zero => simpa [dropBits] using h
  | succ n ih =>
    apply ih
    rw [Nat.succ_add, pow2_succ] at h
    omega

private theorem map_comb_drop {V W : Type} (M : XorMod V) (N : XorMod W)
    (f : V → W) (hzero : f M.zero = N.zero)
    (hadd : ∀ a b, f (M.add a b) = N.add (f a) (f b))
    (retained omitted : List V) (mask : Nat)
    (hkill : ∀ g ∈ retained, f g = N.zero) :
    f (comb M (retained ++ omitted) mask) =
      comb N (omitted.map f) (dropBits retained.length mask) := by
  induction retained generalizing mask with
  | nil =>
    simp only [List.nil_append, List.length_nil, dropBits]
    induction omitted generalizing mask with
    | nil => exact hzero
    | cons g gs ih =>
      simp only [List.map_cons, comb]
      split <;> simp [hadd, ih]
  | cons g gs ih =>
    have hg := hkill g (by simp)
    have hgs : ∀ q ∈ gs, f q = N.zero := fun q hq => hkill q (by simp [hq])
    simp only [List.cons_append, List.length_cons, dropBits, comb]
    split <;> simp [hadd, hg, N.zero_add, ih _ hgs]

/-- Each output has one coefficient mask on the omitted events that works in
    every additive restriction annihilating all retained events. -/
theorem shared_mask {I V W : Type} (M : XorMod V) (N : XorMod W)
    (f : I → V → W)
    (hzero : ∀ i, f i M.zero = N.zero)
    (hadd : ∀ i a b, f i (M.add a b) = N.add (f i a) (f i b))
    (retained omitted : List V) (output : V)
    (hkill : ∀ i g, g ∈ retained → f i g = N.zero)
    (hspan : InSpan M (retained ++ omitted) output) :
    ∃ mask, mask < pow2 omitted.length ∧
      ∀ i, comb N (omitted.map (f i)) mask = f i output := by
  obtain ⟨mask, hmask, heq⟩ := hspan
  rw [List.length_append] at hmask
  refine ⟨dropBits retained.length mask, dropBits_lt _ _ _ hmask, ?_⟩
  intro i
  rw [← map_comb_drop M N (f i) (hzero i) (hadd i) retained omitted mask (hkill i), heq]

end Matmul4x4.Proofs.SharedOutputTags
