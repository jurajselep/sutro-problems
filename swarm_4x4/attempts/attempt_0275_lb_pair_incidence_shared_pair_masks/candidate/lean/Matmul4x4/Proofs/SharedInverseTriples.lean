import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.SharedInverseTriples

open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection InversePairingCharacter
open SharedImageLeaf TaggedAdjacency InverseLeaf

private def xorCode (f g : Fin 16) : Fin 16 :=
  ⟨f.val ^^^ g.val, Nat.xor_lt_two_pow (n := 4) f.isLt g.isLt⟩

private theorem char_xor (t f g : Fin 16) :
    charBit t (xorCode f g) = bxor (charBit t f) (charBit t g) := by
  have h : (finList 16).all (fun t => (finList 16).all (fun f =>
    (finList 16).all (fun g => decide
      (charBit t (xorCode f g) = bxor (charBit t f) (charBit t g))))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h t) f) g)

theorem inverse_pairing_relation (f g h : Fin 16)
    (relation : inverseCode h = xorCode (inverseCode f) (inverseCode g))
    (u v : LinVec) :
    pairing v (applyForm (invForm h) u) =
      bxor (pairing v (applyForm (invForm f) u)) (pairing v (applyForm (invForm g) u)) := by
  simp only [pairing_as_character]
  rw [relation, char_xor]

private theorem paired_preimages [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (f : Fin 16) (hf : 0 < f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (hc : ∀ a b, code (act (adjacency ks f rs) a) = code (act (adjacency ks f rs) b) →
      act (adjacency ks f rs) a = act (adjacency ks f rs) b)
    (x y a b : Cube ks.length)
    (hx : act (adjacency ks f rs) a = x) (hy : act (adjacency ks f rs) b = y) :
    dot a y = pairing (act (directions ks) x) (applyForm (invForm f) (act (directions ks) y)) := by
  let A := adjacency ks f rs
  let X := directions ks
  have right (v : LinVec) :
      act X (act A (act (transpose X) (applyForm (invForm f) v))) = v := by
    rw [act_mul A, act_mul X]
    change act (mul (directions ks) (mul (adjacency ks f rs) (transpose (directions ks))))
      (applyForm (invForm f) v) = v
    rw [factorization rs f ks (fun r hr _ => cover r hr), he]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v) = v
    rw [← form_eq]
    exact apply_inverse f hf v
  let z := act (transpose X) (applyForm (invForm f) (act X y))
  have hz : act A z = y := by
    dsimp only [z]
    rw [← hy]
    exact image_identity (act A) (act X) (act (transpose X)) (applyForm (invForm f))
      code hc right b
  have symmetric : transpose A = A := by
    funext i j
    exact TaggedAdjacency.symmetric ks f rs j i
  calc
    dot a y = dot a (act A z) := by rw [hz]
    _ = dot (act A a) z := by rw [dot_act, symmetric]
    _ = dot x z := by rw [hx]
    _ = pairing (act X x) (applyForm (invForm f) (act X y)) := by
      unfold z
      rw [dot_act]
      rfl

/-- A zero sum of target inverse forms forces the same relation on every pair of
vectors in the common physical image, using any lifts of the first vector.
The codes allow active graphs with singular adjacency matrices. -/
theorem tagged_inverse_triple [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (f g h : Fin 16) (hf : 0 < f.val) (hg : 0 < g.val) (hh : 0 < h.val)
    (relation : (inverseCode h).val = (inverseCode f).val ^^^ (inverseCode g).val)
    (he : ∀ c, selected c rs = omegaMat4 (f16Mat c))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (code : Fin 16 → Cube ks.length → Cube 32)
    (hc : ∀ c ∈ [f, g, h], ∀ a b,
      code c (act (adjacency ks c rs) a) = code c (act (adjacency ks c rs) b) →
      act (adjacency ks c rs) a = act (adjacency ks c rs) b)
    (x y : Cube ks.length) (a b : Fin 16 → Cube ks.length)
    (hx : ∀ c ∈ [f, g, h], act (adjacency ks c rs) (a c) = x)
    (hy : ∀ c ∈ [f, g, h], act (adjacency ks c rs) (b c) = y) :
    dot (a h) y = bxor (dot (a f) y) (dot (a g) y) := by
  have transfer (c : Fin 16) (hm : c ∈ [f, g, h]) (hp : 0 < c.val) :=
    paired_preimages rs ks c hp (he c) cover (code c) (hc c hm)
      x y (a c) (b c) (hx c hm) (hy c hm)
  rw [transfer h (by simp) hh, transfer f (by simp) hf, transfer g (by simp) hg]
  exact inverse_pairing_relation f g h (Fin.ext relation) _ _


/-- A cover of the actual program products satisfies the inverse relations for
one common tagging, on all characters admitting 32-bit image codes. -/
theorem program_inverse_triples (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row,
      rs.map (fun r => (r.u, r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec) [DecidableEq LinVec],
        (∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) →
        ∀ (f g h : Fin 16), 0 < f.val → 0 < g.val → 0 < h.val →
          (inverseCode h).val = (inverseCode f).val ^^^ (inverseCode g).val →
          ∀ (code : Fin 16 → Cube ks.length → Cube 32),
            (∀ c ∈ [f, g, h], ∀ a b,
              code c (act (adjacency ks c rs) a) = code c (act (adjacency ks c rs) b) →
              act (adjacency ks c rs) a = act (adjacency ks c rs) b) →
            ∀ (x y : Cube ks.length) (a b : Fin 16 → Cube ks.length),
              (∀ c ∈ [f, g, h], act (adjacency ks c rs) (a c) = x) →
              (∀ c ∈ [f, g, h], act (adjacency ks c rs) (b c) = y) →
              dot (a h) y = bxor (dot (a f) y) (dot (a g) y) := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs, hp, he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  refine ⟨rs, hp, ?_⟩
  intro ks _ cover f g h hf hg hh relation
  exact tagged_inverse_triple rs ks f g h hf hg hh relation he cover

end Matmul4x4.Proofs.SharedInverseTriples
