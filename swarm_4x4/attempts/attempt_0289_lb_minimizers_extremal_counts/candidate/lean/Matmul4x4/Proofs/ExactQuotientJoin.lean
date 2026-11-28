import Matmul4x4.Proofs.ExteriorQuotient
import Matmul4x4.Proofs.SharedInverseTriples

namespace Matmul4x4.Proofs.ExactQuotientJoin

open Classical Matmul4x4.Spec Algebra FourUse Pigeonhole TaggedAdjacency CharacterRows CharacterIntersection InversePairingCharacter SharedImageLeaf InverseLeaf

/-- The same ordered product expansion serves the inverse-pairing tests and
every quotient budget. Its pairs are the physical exact product collector. -/
theorem shared_expansion (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row,
      rs.map (fun r => (r.u, r.v)) =
        collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ c, selected c rs = omegaMat4 (f16Mat c)) ∧
      (∀ (ks : List LinVec),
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
              dot (a h) y = bxor (dot (a f) y) (dot (a g) y)) ∧
      ∀ (kept other targets : List QuadForm),
        (∀ r ∈ rs, wedge r.u r.v ∈ kept ++ other) →
        (∀ q ∈ targets, InSpan quadXorMod cOutList q) →
        ∀ (eval : Nat → QuadForm → Bool),
        (∀ j, eval j qZero = false) →
        (∀ j x y, eval j (qAdd x y) = bxor (eval j x) (eval j y)) →
        (∀ q ∈ kept, ∀ j < targets.length, eval j q = false) →
        (∀ i j, i < targets.length → j < targets.length →
          eval j (nthDef qZero targets i) = (i == j)) →
        targets.length ≤ other.length := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs, hp, he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  refine ⟨rs, hp, he, ?_, ?_⟩
  · intro ks cover f g h hf hg hh relation
    exact SharedInverseTriples.tagged_inverse_triple rs ks f g h hf hg hh relation he cover
  intro kept other targets hcover htargets eval hz hadd hkill hpiv
  refine ExteriorQuotient.program_budget p hr hc kept other targets ?_
    htargets eval hz hadd hkill hpiv
  intro w hw
  rw [← hp] at hw
  obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp hw
  exact hcover r hrow

private theorem selected_eval_eq (rs : List Row) (f g : Fin 16)
    (eval : QuadForm → Bool) (kept : Row → Prop)
    (ha : ∀ x y, eval (qAdd x y) = bxor (eval x) (eval y))
    (hkill : ∀ r ∈ rs, kept r → eval (wedge r.u r.v) = false)
    (htags : ∀ r ∈ rs, ¬ kept r → charBit f r.tag = charBit g r.tag) :
    eval (selected f rs) = eval (selected g rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ht := ih (fun v hv => hkill v (List.mem_cons_of_mem _ hv))
      (fun v hv => htags v (List.mem_cons_of_mem _ hv))
    classical
    by_cases h : kept r
    · have hzero := hkill r (by simp) h
      simp only [selected]
      cases charBit f r.tag <;> cases charBit g r.tag <;> simp [ha, hzero, ht, false_bxor]
    · have hsame := htags r (by simp) h
      simp only [selected, hsame]
      cases charBit g r.tag <;> simp [ha, ht]

/-- Discarding a set of wedge options also discards their tags from every
quotient test. Two different projected targets must be distinguished by
the tag of at least one actual product outside that set. -/
theorem outside_distinguishes (rs : List Row)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f g : Fin 16) (eval : QuadForm → Bool) (kept : Row → Prop)
    (ha : ∀ x y, eval (qAdd x y) = bxor (eval x) (eval y))
    (hkill : ∀ r ∈ rs, kept r → eval (wedge r.u r.v) = false)
    (hdiff : eval (omegaMat4 (f16Mat f)) ≠ eval (omegaMat4 (f16Mat g))) :
    ∃ r ∈ rs, ¬ kept r ∧ charBit f r.tag ≠ charBit g r.tag := by
  apply Classical.byContradiction
  intro h
  apply hdiff
  rw [← he f, ← he g]
  exact selected_eval_eq rs f g eval kept ha hkill
    (fun r hr hn => Classical.byContradiction (fun hd => h ⟨r, hr, hn, hd⟩))

end Matmul4x4.Proofs.ExactQuotientJoin
