import Matmul4x4.Proofs.TaggedAdjacency

namespace Matmul4x4.Proofs.TruncatedFieldBlock
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection
  SharedImageLeaf TaggedAdjacency

/-- Multiplication table on the three selectors 1, x, x² in
    the companion basis for x⁴+x+1. -/
def selector (i j : Fin 3) : Fin 16 :=
  if i.val + j.val = 4 then 3 else ⟨2 ^ ((i.val + j.val) % 4), by
    have h : (i.val + j.val) % 4 < 4 := Nat.mod_lt _ (by decide)
    have := Nat.pow_lt_pow_right (a := 2) (by decide) h
    exact this⟩

def basis (i : Fin 3) : Fin 16 := selector i 0

/-- The coordinate permutation induced by the identity output matrix. -/
def exchange (i : Fin 32) : Fin 32 :=
  ⟨(i.val % 4) * 4 + (i.val % 16) / 4 + (if i.val < 16 then 16 else 0), by
    split <;> omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
private theorem tableFactor :
    ∀ a b : Fin 3, ∀ i j : Fin 32,
      form (selector a b) i j =
        parity (finList 32) (fun k => form (basis a) i k && form (basis b) (exchange k) j) := by
  decide

/-- All nine compressed blocks factor through the same 32 coordinates. -/
theorem target_factorization :
    ∃ L R : Fin 3 → QuadForm, ∀ a b,
      form (selector a b) = mulForm (L a) (R b) := by
  refine ⟨fun a => form (basis a), fun b k j => form (basis b) (exchange k) j, ?_⟩
  intro a b
  funext i j
  exact tableFactor a b i j

variable [DecidableEq LinVec]

/-- Select the nine blocks from one tagging and one physical operand list. -/
theorem program_blocks (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ ks : List LinVec,
        (∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) →
        ∃ L R : Fin 3 → QuadForm, ∀ a b,
          mul (directions ks) (mul (adjacency ks (selector a b) rs)
            (transpose (directions ks))) = mulForm (L a) (R b) := by
  obtain ⟨rs, hslots, hcompress⟩ := program_factorization p hv
  refine ⟨rs, hslots, ?_⟩
  intro ks hk
  obtain ⟨L,R,hfactor⟩ := target_factorization
  refine ⟨L,R,fun a b => ?_⟩
  rw [hcompress (selector a b) ks (fun r hr _ => hk r hr), ← form_eq, hfactor]

end Matmul4x4.Proofs.TruncatedFieldBlock
