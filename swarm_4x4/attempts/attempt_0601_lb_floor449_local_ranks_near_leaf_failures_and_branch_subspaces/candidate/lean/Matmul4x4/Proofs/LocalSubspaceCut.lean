import Matmul4x4.Proofs.MatchingEndpoints

namespace Matmul4x4.Proofs.LocalSubspaceCut
open Classical Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency MatchingEndpoints

/-- A parity test annihilating every allowed incident label must annihilate
the local visibility pattern on the same set of ordinary selectors. -/
theorem necessary (es : List Label) (tests : List (Fin 16))
    (ordinary : ∀ f∈tests, parity es (bit f) = es.any (visible f))
    (zero : ∀ l∈es, parity tests (fun f => bit f l)=false) :
    parity tests (fun f => es.any (visible f))=false := by
  calc
    _ = parity tests (fun f => parity es (bit f)) :=
      parity_congr _ (fun f hf => (ordinary f hf).symm)
    _ = parity es (fun l => parity tests (fun f => bit f l)) := parity_swap _ _ _
    _ = parity es (fun _ => false) := parity_congr _ zero
    _ = false := parity_false _

/-- The criterion applies at an arbitrary vertex degree, on any covering
physical graph producing the four-bit field pencil. -/
theorem physical (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (x : LinVec) (hx : x∈ks) (tests : List (Fin 16))
    (ordinary : ∀ f∈tests, 0<f.val ∧ (active rs f ks).length=32)
    (allowed : Fin 16 → Prop)
    (tags : ∀ l ∈ ends rs x, allowed l.1)
    (zero : ∀ t, allowed t → ∀ u : Fin 16, parity tests (fun f => bit f (t,u))=false) :
    parity tests (fun f => (ends rs x).any (visible f))=false := by
  apply necessary
  · intro f hf
    obtain ⟨pos,size⟩ := ordinary f hf
    exact local_match rs ks nd cover forms f pos size x hx
  · rintro ⟨t,u⟩ hl
    exact zero t (tags _ hl) u

#print axioms physical
end Matmul4x4.Proofs.LocalSubspaceCut
