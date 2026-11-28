import Matmul4x4.Proofs.MatchingEndpoints
import Matmul4x4.Proofs.Cap448Physical

section
namespace Matmul4x4.Proofs.PhysicalEndpointCensus
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open GlobalEndpointBudget MatchingEndpoints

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

/-- Every valid program at cost 448 or less supplies a single admissible list of
local labels for the finite exclusion. Its entries preserve endpoint multiplicity. -/
theorem of_program (p : Program) (valid : ValidMatmul4x4 p) (cap : p.cost≤448) :
    ∃ products vertices, Admissible products vertices := by
  classical
  obtain ⟨rs,ks,c,_,nd,forms,cover,used,_,profile,_⟩ := Cap448Physical.physical_profiles p valid cap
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
end

section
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
end

section
namespace Matmul4x4.Proofs.FourMaskSound
open Pigeonhole MatchingEndpoints CharacterIntersection PhysicalEndpointCensus

private theorem vtable : ∀ t f : F, (vmask t).testBit f.val = visible f (t,0) := by decide +kernel
private theorem mtable : ∀ t h f : F, (mmask (t,h)).testBit f.val = bit f (t,h) := by
  set_option maxRecDepth 16384 in decide +kernel

theorem support_at (es : Vertex) (f : F) : (support es).testBit f.val = es.any (visible f) := by
  induction es with
  | nil => simp [support]
  | cons l es ih =>
    simp only [support,Nat.testBit_or,ih,List.any_cons]
    rw [vtable]
    rfl

theorem match_at (es : Vertex) (f : F) : (matchWord es).testBit f.val = parity es (bit f) := by
  induction es with
  | nil => simp [matchWord]
  | cons l es ih =>
    simp only [matchWord,Nat.testBit_xor,mtable l.1 l.2 f,ih,parity_cons]
    cases bit f l <;> cases parity es (bit f) <;> rfl

def Compatible (low : Nat) (es : Vertex) := ((support es ^^^ matchWord es) &&& low) = 0
def Ordinary (vs : List Vertex) (low : Nat) :=
  ∀ f : F, low.testBit f.val = true → 0<f.val ∧ occupied vs f=32

theorem compatible (p : Nat) (vs : List Vertex) (a : Admissible p vs) (low : Nat)
    (small : low<65536) (ord : Ordinary vs low) (es : Vertex) (hm : es∈vs) : Compatible low es := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
  by_cases hi : i<16
  · let f : F := ⟨i,hi⟩
    cases h : low.testBit i with
    | false => simp [h]
    | true =>
      obtain ⟨hf,hocc⟩ := ord f h
      change (((support es).testBit f.val ^^ (matchWord es).testBit f.val) && true) = false
      rw [support_at,match_at,a.local_bits es hm f hf hocc]
      simp
  · have hp : 2^16 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small hp), Bool.and_false]

private theorem hit_count (fs : List F) (es : Vertex) :
    (fs.filter (fun f => (support es).testBit f.val)).length =
    sumList (fun f => b2n (es.any (visible f))) fs := by
  simp only [support_at, GlobalEndpointBudget.count_indicator]

private theorem sum_vertices (vs : List Vertex) (fs : List F) :
    sumList (fun es => weight (support es) fs) vs = sumList (occupied vs) fs := by
  simp only [weight,hit_count]
  rw [EndpointStarBudget.swap]
  change _ = sumList (fun f => (vs.filter (fun es => es.any (visible f))).length) fs
  simp only [GlobalEndpointBudget.count_indicator]

private theorem sum_constant {α : Type} (xs : List α) (w : α → Nat) (n : Nat)
    (h : ∀ x∈xs, w x=n) : sumList w xs=n*xs.length := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList_cons,List.length_cons,h x (by simp),ih (fun y hy => h y (by simp [hy])),Nat.mul_succ]; omega

/-- Equal size lists of ordinary selectors have equal total occupancy. A pointwise
imbalance of even one unit at every leaf contradicts its positive multiplicity. -/
theorem balance (p : Nat) (vs : List Vertex) (a : Admissible p vs) (pos neg : List F)
    (len : pos.length=neg.length)
    (po : ∀ f∈pos, occupied vs f=32) (ne : ∀ f∈neg, occupied vs f=32)
    (localBound : ∀ es∈vs, weight (support es) neg + b2n (es.length==1) ≤ weight (support es) pos) : False := by
  have h := sumList_le _ _ vs localBound
  simp only [sumList_add,sum_vertices,GlobalEndpointBudget.count_indicator,sum_constant pos _ 32 po,
    sum_constant neg _ 32 ne,len] at h
  have empty : leaves vs=0 := by unfold leaves; omega
  have lf := a.leaf_count
  have prof := a.profile
  simp only [Cap448Physical.joinedProfiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at prof
  rcases prof with h|h|h|h <;> obtain ⟨_,_,_,_⟩ := h <;> omega

theorem leaf_ok {low : Nat} {l : Label} (c : Compatible low [l]) : leafOK low l.1 l.2 = true := by
  simpa [Compatible,support,matchWord,leafOK] using c
theorem pair_ok {low : Nat} {a b : Label} (c : Compatible low [a,b]) : pairOK low a.1 a.2 b.1 b.2 = true := by
  simpa [Compatible,support,matchWord,pairOK] using c

end Matmul4x4.Proofs.FourMaskSound
end
