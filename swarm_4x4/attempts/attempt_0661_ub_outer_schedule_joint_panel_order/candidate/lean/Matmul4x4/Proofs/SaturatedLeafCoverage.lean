import Matmul4x4.Proofs.PhysicalEndpointCensus

namespace Matmul4x4.Proofs.SaturatedLeafCoverage
open Pigeonhole MatchingEndpoints PhysicalEndpointCensus

/-- A vertex that is both a leaf and occupied by a selector contributes twice to
the two separate counts. All remaining vertices contribute at most once. -/
private theorem cover_bound (vs : List Vertex) (f : Fin 16) :
    leaves vs + occupied vs f ≤ vs.length +
      (vs.filter (fun es => es.length==1 && es.any (visible f))).length := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons es vs ih =>
    cases h : es.length==1 <;> cases on : es.any (visible f) <;>
      simp only [leaves, occupied, List.filter_cons, h, on, Bool.false_and,
        Bool.true_and, ite_true, ite_false, Bool.false_eq_true, List.length_cons] at ih ⊢ <;> omega

/-- In all four physical profiles, every nonzero selector is visible on a leaf. -/
theorem active_leaf (p : Nat) (vs : List Vertex) (a : Admissible p vs) (s : Fin 16) (hs : 0<s.val) :
    ∃ l : Label, [l]∈vs ∧ visible s l=true := by
  have needed := a.floor s hs
  have balance := a.leaf_count
  have cover := cover_bound vs s
  have profile := a.profile
  simp only [Cap448Physical.joinedProfiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profile
  have pos : 0 < (vs.filter (fun es => es.length==1 && es.any (visible s))).length := by
    rcases profile with h|h|h|h <;> obtain ⟨_,_,_,_⟩ := h <;> omega
  obtain ⟨es,mem⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨hv,hit⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true] at hit
  obtain ⟨size,light⟩ := hit
  have sz : es.length=1 := by simpa using size
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp sz
  exact ⟨l,hv,by simpa using light⟩

/-- A selector can interrogate every candidate leaf label using only the list of
exceptional selectors and ordinary finite character tests. -/
theorem necessary (p : Nat) (vs : List Vertex) (a : Admissible p vs) (s : Fin 16) (hs : 0<s.val) :
    ∃ l : Label, visible s l=true ∧ ∀ f : Fin 16, 0<f.val → occupied vs f=32 →
      bit f l = visible f l := by
  obtain ⟨l,mem,on⟩ := active_leaf p vs a s hs
  refine ⟨l,on,?_⟩
  intro f hf hsize
  simpa [bxor_false] using a.local_bits [l] mem f hf hsize

/-- A lookup witness suffices whenever every label lit at one probe selector
fails at some ordinary selector outside the proposed exception mask. -/
theorem exclude_mask (p : Nat) (vs : List Vertex) (a : Admissible p vs)
    (mask : Nat) (s : Fin 16) (hs : 0<s.val)
    (ordinary : ∀ f : Fin 16, 0<f.val → mask.testBit f.val=false → occupied vs f=32)
    (certificate : ∀ l : Label, visible s l=true → ∃ f : Fin 16,
      0<f.val ∧ mask.testBit f.val=false ∧ bit f l ≠ visible f l) : False := by
  obtain ⟨l,on,good⟩ := necessary p vs a s hs
  obtain ⟨f,hf,low,bad⟩ := certificate l on
  exact bad (good f hf (ordinary f hf low))

/-- The four exceptions 1,2,3,4 leave no feasible leaf visible to selector 8.
The proof does not distinguish the three possible high/near profiles on that set. -/
theorem no_first_four (p : Nat) (vs : List Vertex) (a : Admissible p vs)
    (ordinary : ∀ f : Fin 16, 0<f.val → (30 : Nat).testBit f.val=false → occupied vs f=32) :
    False := by
  apply exclude_mask p vs a 30 8 (by decide) ordinary
  have h : ∀ (t h : Fin 16), visible 8 (t,h)=true → ∃ f : Fin 16,
      0<f.val ∧ (30 : Nat).testBit f.val=false ∧ bit f (t,h) ≠ visible f (t,h) := by
    set_option maxRecDepth 16384 in decide +kernel
  exact fun l => h l.1 l.2

#print axioms no_first_four
#print axioms necessary
end Matmul4x4.Proofs.SaturatedLeafCoverage
