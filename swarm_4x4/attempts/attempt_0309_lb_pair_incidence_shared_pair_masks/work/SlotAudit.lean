import Matmul4x4.Proofs.TaggedAdjacency
namespace Matmul4x4.Proofs.SlotAudit
open Pigeonhole CharacterRows
open Matmul4x4.Spec Algebra TaggedAdjacency

variable [DecidableEq LinVec]

/-- A zero restricted tag consumes a physical slot and contributes no character adjacency. -/
theorem zero_slot (ks : List LinVec) (f : Fin 16) (r : Row) (rest : List Row)
    (zero : r.tag = 0) :
    adjacency ks f (r::rest) = adjacency ks f rest := by
  have off : charBit f 0 = false :=
    of_decide_eq_true (forall_fin_of_all (fun t => decide (charBit t 0 = false)) (by decide) f)
  simp [adjacency,zero,off]

/-- Two selected occurrences of the same unordered pair cancel even if their
physical operand order differs. -/
theorem cancel_pair (ks : List LinVec) (f : Fin 16) (r s : Row) (rest : List Row)
    (rOn : charBit f r.tag = true) (sOn : charBit f s.tag = true)
    (same : (r.u = s.u ∧ r.v = s.v) ∨ (r.u = s.v ∧ r.v = s.u)) :
    adjacency ks f (r::s::rest) = adjacency ks f rest := by
  have identical : edge ks r.u r.v = edge ks s.u s.v := by
    rcases same with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]
    · rw [u,v]
      funext i j
      change bxor _ _ = bxor _ _
      exact bxor_comm _ _
  simp only [adjacency,rOn,sOn,ite_true,identical]
  funext i j
  change bxor _ (bxor _ _) = _
  rw [←bxor_assoc,bxor_self,false_bxor]

#print axioms zero_slot
#print axioms cancel_pair
end Matmul4x4.Proofs.SlotAudit
