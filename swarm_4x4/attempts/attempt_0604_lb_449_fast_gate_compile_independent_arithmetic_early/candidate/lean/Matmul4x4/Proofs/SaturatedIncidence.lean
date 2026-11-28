import Matmul4x4.Proofs.TaggedAdjacency

namespace Matmul4x4.Proofs.SaturatedIncidence
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency

/-- On a support of size 32 the right inverse of the direction matrix is also
a left inverse. This holds for every coordinate vector, including each unit. -/
theorem square_inverse {n : Nat} (hlen : n = 32) (f : Fin 16) (hf : 0 < f.val)
    (M : Matrix n n) (X : Matrix 32 n)
    (factor : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f)) (v : Cube n) :
    act M (act (transpose X) (applyForm (invForm f) (act X v))) = v := by
  subst n
  have right (w : Cube 32) : act X (act M (act (transpose X) (applyForm (invForm f) w))) = w := by
    rw [act_mul M (transpose X), act_mul X, factor]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) w) = w
    rw [← form_eq]
    exact apply_inverse f hf w
  exact image_identity id (act X) (fun z => act M (act (transpose X) z))
    (applyForm (invForm f)) id (fun _ _ h => h) right v

/-- Each occupied physical direction contributes a one on the diagonal of the
projector at every low selector of the same physical row list. -/
theorem diagonal [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Fin 16) (hf : 0 < f.val) (hsize : (active rs f ks).length = 32)
    (i : Fin (active rs f ks).length) :
    let vertices := active rs f ks
    let X := directions vertices
    act (adjacency vertices f rs)
      (act (transpose X) (applyForm (invForm f) (act X (unit i)))) i = true := by
  have factor := (factorization rs f (active rs f ks) (active_cover rs f ks cover)).trans (forms f)
  have h := congrFun (square_inverse hsize f hf _ _ factor (unit i)) i
  simpa [unit] using h

#print axioms diagonal
end Matmul4x4.Proofs.SaturatedIncidence
