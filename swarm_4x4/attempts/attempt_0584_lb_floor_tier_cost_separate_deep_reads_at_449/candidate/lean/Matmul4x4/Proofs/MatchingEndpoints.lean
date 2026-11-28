import Matmul4x4.Proofs.PhysicalMatching
import Matmul4x4.Proofs.ContractedEndpointBudget

namespace Matmul4x4.Proofs.MatchingEndpoints
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency
open InversePairingCharacter GlobalEndpointBudget PhysicalMatching

abbrev Label := Fin 16 × Fin 16
def label (r : Row) : Label := (r.tag, functional r.u r.v)
def visible (f : Fin 16) (l : Label) : Bool := charBit f l.1
def bit (f : Fin 16) (l : Label) : Bool := visible f l && charBit l.2 (inverseCode f)

variable [DecidableEq LinVec]
/-- Both ends of each product carry its same label, even if its ends coincide. -/
def ends (rs : List Row) (x : LinVec) : List Label :=
  ((rs.filter (fun r => r.u==x)).map label) ++ ((rs.filter (fun r => r.v==x)).map label)

theorem tags_eq (rs : List Row) (x : LinVec) :
    (ends rs x).map Prod.fst = tags rs x := by
  simp [ends, tags, star, occurrences, List.filter_map, List.map_map, Function.comp_def, label]

theorem length_eq (rs : List Row) (x : LinVec) :
    (ends rs x).length = ContractedEndpointBudget.degree rs x := by
  simp only [ContractedEndpointBudget.degree, ←tags_eq, List.length_map]

private theorem filtered (rs : List Row) (x : LinVec) (test : Label → Bool) :
    (ends rs x).filter test = ends (rs.filter (fun r => test (label r))) x := by
  simp only [ends, List.filter_append, List.filter_map, List.filter_filter, Function.comp_def]
  simp only [Bool.and_comm (test _)]

theorem double_count (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (test : Label → Bool) :
    sumList (fun x => ((ends rs x).filter test).length) ks =
      2 * (rs.filter (fun r => test (label r))).length := by
  simp only [filtered, length_eq, ContractedEndpointBudget.degree]
  exact degree_total ks _ nd (fun r hr => cover _ (List.mem_filter.mp hr).1)

omit [DecidableEq LinVec] in
private theorem append_parity {α : Type} (xs ys : List α) (f : α → Bool) :
    parity (xs++ys) f = bxor (parity xs f) (parity ys f) := by
  induction xs with
  | nil => simp [false_bxor]
  | cons x xs ih => simp [ih,bxor_assoc]

omit [DecidableEq LinVec] in
private theorem parity_end {α : Type} (xs : List α) (p : α → Bool) (l : α → Label)
    (test : Label → Bool) :
    parity ((xs.filter p).map l) test = parity xs (fun x => test (l x) && p x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,false_bxor]

theorem local_match (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Fin 16) (hf : 0 < f.val) (hsize : (active rs f ks).length = 32)
    (x : LinVec) (hx : x∈ks) :
    parity (ends rs x) (bit f) = (ends rs x).any (visible f) := by
  have left : parity (ends rs x) (bit f) = parity rs (fun r => matched f r && incident x r) := by
    rw [ends,append_parity,parity_end,parity_end, ←parity_xor]
    apply parity_congr
    intro r _
    change bxor (matched f r && (r.u==x)) (matched f r && (r.v==x)) = _
    simp only [incident, Bool.beq_eq_decide_eq]
    cases matched f r <;> cases decide (r.u=x) <;> cases decide (r.v=x) <;> rfl
  rw [left,matching_parity rs ks cover forms f hf hsize x]
  have active_eq := active_filter ks (occurrences rs) nd f
  change decide (x∈CharacterCount.activeKeys charBit f ks (occurrences rs)) = _
  rw [active_eq]
  have same : (ends rs x).any (visible f) = (tags rs x).any (charBit f) := by
    rw [←tags_eq]
    rw [List.any_map]
    rfl
  rw [same]
  change decide (x∈ks.filter (fun k => (tags rs k).any (charBit f))) = _
  cases h : (tags rs x).any (charBit f) <;> simp only [List.mem_filter, hx, true_and, h] <;> decide

#print axioms double_count
#print axioms local_match
end Matmul4x4.Proofs.MatchingEndpoints
