import Matmul4x4.Proofs.MatchingEndpoints
import Matmul4x4.Proofs.Cap448Physical

namespace Matmul4x4.Proofs.PhysicalEndpointCensus
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open GlobalEndpointBudget MatchingEndpoints Classical

abbrev Vertex := List Label
def occupied (vertices : List Vertex) (f : Fin 16) :=
  (vertices.filter (fun es => es.any (visible f))).length

def high (vertices : List Vertex) :=
  (finList 16).filter (fun f => decide (0<f.val ∧ 34≤occupied vertices f))

def near (vertices : List Vertex) :=
  (finList 16).filter (fun f => decide (0<f.val ∧ occupied vertices f=33))

def leaves (vertices : List Vertex) := (vertices.filter (fun es => es.length==1)).length

/-- Finite data for the certificate checker. This predicate only involves naturals,
lists, and four-bit product labels, with no physical operand vectors. -/
structure Admissible (products : Nat) (vertices : List Vertex) : Prop where
  profile : (products,0,vertices.length,0,0,(high vertices).length,(near vertices).length)
              ∈ Cap448Physical.joinedProfiles
  shape : ∀ es∈vertices, (es.length=1 ∨ es.length=2) ∧ es.map Prod.fst ≠ [0]
  leaf_count : leaves vertices + 2*products = 2*vertices.length
  floor : ∀ f : Fin 16, 0<f.val → 32 ≤ occupied vertices f
  local_bits : ∀ es∈vertices, ∀ f : Fin 16, 0<f.val → occupied vertices f=32 →
      parity es (bit f) = es.any (visible f)
  even_ends : ∀ test : Label → Bool, ∃ k, sumList (fun es => (es.filter test).length) vertices = 2*k

private theorem sum_map {α β : Type} (xs : List α) (g : α → β) (w : β → Nat) :
    sumList w (xs.map g) = sumList (fun x => w (g x)) xs := by
  induction xs <;> simp [sumList, *]

private theorem below_sum {α : Type} (w : α → Nat) (xs : List α) (x : α) (h : x∈xs) :
    w x ≤ sumList w xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [sumList_cons]
    rcases List.mem_cons.mp h with e|e
    · subst a; omega
    · have := ih e; omega

private theorem leaf_eq (vs : List Vertex) (shape : ∀ es∈vs, es.length=1 ∨ es.length=2) :
    leaves vs + sumList List.length vs = 2*vs.length := by
  induction vs with
  | nil => rfl
  | cons es vs ih =>
    have h := ih (fun x hx => shape x (List.mem_cons_of_mem _ hx))
    rcases shape es (by simp) with one|two
    · simp [leaves,one,sumList] at h ⊢; omega
    · simp [leaves,two,sumList] at h ⊢; omega

private theorem projected {r c d b z h n : Nat}
    (hm : (r,c,d,b,z,h,n) ∈ Cap448Physical.joinedProfiles) : c=0 ∧ b=0 ∧ z=0 := by
  simp only [Cap448Physical.joinedProfiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with h|h|h|h <;> obtain ⟨_,hc,_,hb,hz,_⟩ := h <;> exact ⟨hc,hb,hz⟩

/-- These four profiles are obstructed by the tagged graph itself, independently
of any bound on the program's cost. -/
theorem of_profile (rs : List Row) (ks : List LinVec) (c : Nat) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<ContractedEndpointBudget.degree rs k)
    (profile : (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
      (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ Cap448Physical.joinedProfiles) :
    ∃ products vertices, Admissible products vertices := by
  classical
  let vs := ks.map (ends rs)
  have occ (f : Fin 16) : occupied vs f = (active rs f ks).length := by
    simp only [vs,occupied,List.filter_map,List.length_map,active,active_filter ks _ nd]
    congr 1
    apply List.filter_congr
    intro k _
    change (ends rs k).any (fun l => charBit f l.1) = (tags rs k).any (charBit f)
    rw [←tags_eq, List.any_map]
    rfl
  have hh : high vs = AllLeafFailures.high rs ks := by simp only [high,AllLeafFailures.high,occ]
  have hn : near vs = AllLeafFailures.near rs ks := by simp only [near,AllLeafFailures.near,occ]
  have ⟨hc,hb,hz⟩ := projected profile
  have shape (es) (hm : es∈vs) : (es.length=1 ∨ es.length=2) ∧ es.map Prod.fst≠[0] := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    rw [length_eq,tags_eq]
    have nonzero := used x hx
    have total : sumList (fun x => ContractedEndpointBudget.degree rs x - 2) ks = 0 := hb
    have small := below_sum (fun x => ContractedEndpointBudget.degree rs x - 2) ks x hx
    constructor
    · omega
    intro h
    have mem : x ∈ GlobalEndpointBudget.zeroLeaves ks rs := by
      apply List.mem_filter.mpr
      exact ⟨hx,by simp [h]⟩
    have zero : (GlobalEndpointBudget.zeroLeaves ks rs).length=0 := hz
    rw [List.length_eq_zero_iff.mp zero] at mem
    contradiction
  refine ⟨rs.length,vs,?_⟩
  constructor
  · rw [hh,hn]
    simpa only [hc,hb,hz,vs,List.length_map] using profile
  · exact shape
  · have total : sumList List.length vs = 2*rs.length := by
      simp only [vs,sum_map,length_eq,ContractedEndpointBudget.degree]
      exact degree_total ks rs nd cover
    have h := leaf_eq vs (fun x hx => (shape x hx).1)
    rwa [total] at h
  · intro f hf
    rw [occ]
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 ab ba
    intro i
    rw [←forms]
    exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  · intro es hm f hf h32
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact local_match rs ks nd cover forms f hf ((occ f).symm.trans h32) x hx
  · intro test
    refine ⟨(rs.filter (fun r => test (label r))).length,?_⟩
    simp only [vs,sum_map]
    exact double_count rs ks nd cover test

/-- Every valid program at cost 448 or less supplies a single admissible list of
local labels for the finite exclusion. Its entries preserve endpoint multiplicity. -/
theorem of_shallow (p : Program) (valid : ValidMatmul4x4 p) (budget : Cap448FamilyProgram.shallow p≤387) :
    ∃ products vertices, Admissible products vertices := by
  classical
  obtain ⟨rs,ks,c,_,nd,forms,cover,used,_,profile,_⟩ := Cap448Physical.shallow_profiles p valid budget
  exact of_profile rs ks c nd forms cover used profile

theorem of_program (p : Program) (valid : ValidMatmul4x4 p) (cap : p.cost≤448) :
    ∃ products vertices, Admissible products vertices :=
  of_shallow p valid (Cap448FamilyProgram.shallow_of_cost p valid cap)

theorem cost_ge_449_of_exclusion
    (exclude : ∀ p vs, Admissible p vs → False) (p : Program) (valid : ValidMatmul4x4 p) :
    449 ≤ p.cost := by
  by_cases h : p.cost≤448
  · obtain ⟨n,vs,ha⟩ := of_program p valid h
    exact (exclude n vs ha).elim
  · omega

#print axioms of_program
#print axioms cost_ge_449_of_exclusion
end Matmul4x4.Proofs.PhysicalEndpointCensus
