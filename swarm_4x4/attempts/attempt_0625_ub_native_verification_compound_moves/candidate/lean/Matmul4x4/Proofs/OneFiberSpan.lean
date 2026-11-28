import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.OneFiberSpan

open Matmul4x4.Spec Pigeonhole Algebra FourUse

/-- A combination from a target subspace and one of its nonzero cosets
has a normal form in the span of the translated generators, plus either
zero or the coset representative. -/
private theorem normalize {V : Type} (M : XorMod V) (pool : List V) (w : V)
    (gs : List V)
    (hg : ∀ g ∈ gs, InSpan M pool g ∨ InSpan M pool (M.add g w)) (mask : Nat) :
    ∃ u, InSpan M pool u ∧ (comb M gs mask = u ∨ comb M gs mask = M.add u w) := by
  induction gs generalizing mask with
  | nil => exact ⟨M.zero, inSpan_zero M pool, Or.inl rfl⟩
  | cons g rest ih =>
    obtain ⟨u, hu, he⟩ := ih (fun v hv => hg v (List.Mem.tail _ hv)) (mask / 2)
    simp only [comb]
    split
    · rcases hg g (List.Mem.head _) with hh | hh
      · refine ⟨M.add g u, inSpan_add M pool hh hu, ?_⟩
        rcases he with he | he
        · exact Or.inl (congrArg (M.add g) he)
        · exact Or.inr (by rw [he, M.add_assoc])
      · have hcancel : M.add (M.add g w) w = g := by
          rw [M.add_assoc, M.add_self, M.add_zero]
        refine ⟨M.add (M.add g w) u, inSpan_add M pool hh hu, ?_⟩
        rcases he with he | he
        · right
          rw [he, M.add_assoc, M.add_comm u w, ← M.add_assoc, hcancel]
        · left
          rw [he, M.add_assoc, M.add_comm u w, ← M.add_assoc]
    · exact ⟨u, hu, he⟩

/-- Translate the one allowed nonzero coset by its representative. If
all translated generators lie in the target subspace, any realisable
target must lie in the span of those translated generators. -/
theorem target_mem {V : Type} (M : XorMod V) (base pool gs : List V) (w target : V)
    (hw : ¬ InSpan M base w) (hsub : ∀ x ∈ pool, InSpan M base x)
    (hg : ∀ x ∈ gs, InSpan M pool x ∨ InSpan M pool (M.add x w))
    (ht : InSpan M base target) (hreal : InSpan M gs target) :
    InSpan M pool target := by
  obtain ⟨mask, _, hmask⟩ := hreal
  obtain ⟨u, hu, he⟩ := normalize M pool w gs hg mask
  rw [hmask] at he
  rcases he with he | he
  · rwa [he]
  · have hub : InSpan M base u := inSpan_mono M pool hsub hu
    have hsum := inSpan_add M base hub ht
    rw [he, ← M.add_assoc, M.add_self, M.zero_add] at hsum
    exact (hw hsum).elim

/-- Apply the coset obstruction to the actual product occurrences of a
program. The base may contain the retained option span and the output span.
The pool may contain every allowed translated option in the chosen coset. -/
theorem program_target_mem (p : Program) (hv : ValidMatmul4x4 p)
    (base pool : List QuadForm) (w : QuadForm)
    (hw : ¬ InSpan quadXorMod base w)
    (hsub : ∀ x ∈ pool, InSpan quadXorMod base x)
    (hcover : ∀ e ∈ collectEssMulWedgesExact
        (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs,
      InSpan quadXorMod pool (wedge e.1 e.2) ∨
      InSpan quadXorMod pool (qAdd (wedge e.1 e.2) w))
    (i j : Fin 4) (ht : InSpan quadXorMod base (cOut i j)) :
    InSpan quadXorMod pool (cOut i j) := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
  refine target_mem quadXorMod base pool _ w _ hw hsub ?_ ht
    (ExactProducts.spans_outputs p hr hc i j)
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact hcover e he

end Matmul4x4.Proofs.OneFiberSpan
