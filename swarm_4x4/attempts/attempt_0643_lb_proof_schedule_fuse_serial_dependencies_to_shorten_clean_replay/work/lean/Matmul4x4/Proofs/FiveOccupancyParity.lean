import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.InversePairingCharacter
import Matmul4x4.Proofs.ContractedEndpointBudget
import Matmul4x4.Proofs.Cap448Physical
import Matmul4x4.Proofs.FourMaskCalculations
import Matmul4x4.Proofs.FourMaskIndex

section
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
end

section
namespace Matmul4x4.Proofs.PhysicalMatching
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency
open InverseLeaf InversePairingCharacter

private theorem inverse_symm : ∀ (f : Fin 16) (i j : Fin 32), invForm f i j = invForm f j i := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem dot_comm {n : Nat} (a b : Cube n) : dot a b = dot b a := by
  apply parity_congr
  intro i _
  exact Bool.and_comm _ _

theorem symmetric_pairing (f : Fin 16) (u v : LinVec) :
    pairing v (applyForm (invForm f) u) = pairing u (applyForm (invForm f) v) := by
  change dot v (act (invForm f) u) = dot u (act (invForm f) v)
  rw [dot_act,dot_comm]
  have symm : transpose (invForm f) = invForm f := funext (fun i => funext (fun j => inverse_symm f j i))
  rw [symm]

def matched (f : Fin 16) (r : Row) : Bool :=
  charBit f r.tag && charBit (functional r.u r.v) (inverseCode f)

variable [DecidableEq LinVec]

def incident (x : LinVec) (r : Row) : Bool := bxor (decide (r.u=x)) (decide (r.v=x))

private theorem pos_dot (ks : List LinVec) (u y : LinVec) (hu : u∈ks) :
    dot (position ks u) (act (transpose (directions ks)) y) = pairing u y := by
  rw [dot_comm, ←dot_act, recover_direction ks u hu, dot_comm]
  rfl

omit [DecidableEq LinVec] in
private theorem distribute (a b c : Bool) :
    (bxor a b && c) = bxor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem edge_action (ks : List LinVec) (x u v y : LinVec) (hx : x∈ks)
    (hu : u∈ks) (hv : v∈ks) :
    act (edge ks u v) (act (transpose (directions ks)) y) (index ks x hx) =
    bxor (pairing v y && decide (u=x)) (pairing u y && decide (v=x)) := by
  let z := act (transpose (directions ks)) y
  let ii := index ks x hx
  change parity (finList ks.length) (fun j => bxor (position ks u ii && position ks v j)
    (position ks v ii && position ks u j) && z j) = _
  have move (a b c : Bool) : ((a && b) && c) = ((b && c) && a) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [distribute, move (position ks u ii), move (position ks v ii), parity_xor, parity_and]
  change bxor (dot (position ks v) z && position ks u ii)
    (dot (position ks u) z && position ks v ii) = _
  rw [pos_dot ks v y hv, pos_dot ks u y hu, position_index, position_index]

private theorem adjacent_action (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length)
    (z : Cube ks.length) : act (adjacency ks f rs) z i =
    parity rs (fun r => charBit f r.tag && act (edge ks r.u r.v) z i) := by
  induction rs with
  | nil => simp [act,adjacency]
  | cons r rs ih =>
    cases h : charBit f r.tag with
    | false => simp [adjacency,h,ih,false_bxor]
    | true =>
      simp only [adjacency,h,ite_true,parity_cons,Bool.true_and]
      change parity (finList ks.length) (fun j => bxor (edge ks r.u r.v i j) (adjacency ks f rs i j) && z j) = _
      simp only [distribute, parity_xor]
      change bxor (act (edge ks r.u r.v) z i) (act (adjacency ks f rs) z i) = _
      rw [ih]

private theorem row_bit (f : Fin 16) (r : Row) (x : LinVec) :
    (charBit f r.tag && bxor (pairing r.v (applyForm (invForm f) x) && decide (r.u=x))
      (pairing r.u (applyForm (invForm f) x) && decide (r.v=x))) =
    (matched f r && incident x r) := by
  unfold matched incident
  rw [←pairing_as_character]
  by_cases hu : r.u=x <;> by_cases hv : r.v=x
  · simp [hu,hv,bxor_self]
  · subst x
    simp [hv, bxor_false]
  · rw [←hv, symmetric_pairing f r.v r.u]
    simp_all [false_bxor]
  · simp [hu,hv,false_bxor]

/-- A single four-bit inverse label per physical product supplies its matched bit at both
ends for every selector. At support 32 the incident parity equals physical occupancy. -/
theorem matching_parity (rs : List Row) (ks : List LinVec)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Fin 16) (hf : 0 < f.val) (hsize : (active rs f ks).length = 32) (x : LinVec) :
    parity rs (fun r => matched f r && incident x r) = decide (x ∈ active rs f ks) := by
  let vs := active rs f ks
  have lit := active_cover rs f ks cover
  by_cases hx : x∈vs
  · have factor := (factorization rs f vs lit).trans (forms f)
    have h := congrFun (SaturatedIncidence.square_inverse hsize f hf _ _ factor (position vs x)) (index vs x hx)
    rw [recover_direction vs x hx, position_index, adjacent_action] at h
    have eq := parity_congr rs (f := fun r => charBit f r.tag &&
        act (edge vs r.u r.v) (act (transpose (directions vs)) (applyForm (invForm f) x)) (index vs x hx))
      (g := fun r => matched f r && incident x r) (by
        intro r hr
        cases hbit : charBit f r.tag with
        | false => simp [matched, hbit]
        | true =>
          obtain ⟨hu,hv⟩ := lit r hr hbit
          simpa only [hbit, edge_action vs x r.u r.v _ hx hu hv] using row_bit f r x)
    rw [eq] at h
    simpa [vs,show x∈active rs f ks from hx] using h
  · have empty : parity rs (fun r => matched f r && incident x r) = false := by
      apply Eq.trans _ (parity_false rs)
      apply parity_congr
      intro r hr
      cases bit : charBit f r.tag with
      | false => simp [matched,bit]
      | true =>
        obtain ⟨hu,hv⟩ := lit r hr bit
        have eu : r.u≠x := fun eq => hx (eq ▸ hu)
        have ev : r.v≠x := fun eq => hx (eq ▸ hv)
        simp [incident,eu,ev,false_bxor]
    simpa [vs,show x∉active rs f ks from hx] using empty

#print axioms matching_parity
end Matmul4x4.Proofs.PhysicalMatching
end

section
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
end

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

section
namespace Matmul4x4.Proofs.FourMaskCheck
open Pigeonhole PhysicalEndpointCensus MatchingEndpoints FourMaskSound

private theorem getF {g : F → Bool} (h : allF g=true) (x : F) : g x=true :=
  List.all_eq_true.mp h x (mem_finList x)

theorem sound (p : Nat) (vs : List Vertex) (a : Admissible p vs) (c : Cert)
    (ord : Ordinary vs (low c)) (checked : check c=true) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨small,cert⟩ := checked
  have co := compatible p vs a (low c) small ord
  by_cases hp : c.probe≠0
  · rw [if_pos hp] at cert
    obtain ⟨l,mem,hit⟩ := SaturatedLeafCoverage.active_leaf p vs a c.probe (Nat.pos_of_ne_zero (fun h => hp (Fin.ext h)))
    have good := leaf_ok (co _ mem)
    have vt : (vmask l.1).testBit c.probe.val=true := by
      have h := support_at [l] c.probe
      simpa [support,hit] using h
    have v := getF (g := _) cert l.1
    simp only [vt,Bool.not_true,Bool.false_or] at v
    have miss := getF v l.2
    simp [good] at miss
  · rw [if_neg hp] at cert
    simp only [Bool.and_eq_true,beq_iff_eq] at cert
    obtain ⟨⟨⟨len,ordinary⟩,lc⟩,pc⟩ := cert
    apply balance p vs a c.pos c.neg len
    · intro f hf; exact (ord f (List.all_eq_true.mp ordinary _ (List.mem_append_left _ hf))).2
    · intro f hf; exact (ord f (List.all_eq_true.mp ordinary _ (List.mem_append_right _ hf))).2
    intro es hm
    obtain ⟨shape,nz⟩ := a.shape es hm
    rcases shape with one|two
    · obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
      have g := leaf_ok (co _ hm)
      have notzero : l.1 ≠ 0 := by intro eq; exact nz (by simp [eq])
      have lb := getF lc l.1
      simp only [show (l.1==0)=false by simpa using notzero, Bool.false_or,Bool.or_eq_true,
        decide_eq_true_eq] at lb
      rcases lb with yes|no
      · simpa [support,b2n] using yes
      · have miss := getF no l.2; simp [g] at miss
    · have split : ∃ l j, es=[l,j] := by
        cases es with
        | nil => contradiction
        | cons l tail =>
          have ht : tail.length=1 := by simpa using two
          obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp ht
          exact ⟨l,j,rfl⟩
      obtain ⟨l,j,rfl⟩ := split
      have g := pair_ok (co _ hm)
      have lb := getF (getF pc l.1) j.1
      simp only [Bool.or_eq_true,decide_eq_true_eq] at lb
      rcases lb with yes|no
      · simpa [support,b2n] using yes
      · have miss := getF (getF no l.2) j.2; simp [g] at miss

#print axioms sound
end Matmul4x4.Proofs.FourMaskCheck
end

section
namespace Matmul4x4.Proofs.FourMaskOutcome
open Pigeonhole PhysicalEndpointCensus FourMaskCheck FourMaskData FourMaskSound
private theorem key_bit (i j k l f : F) :
    (key i j k l).testBit f.val=decide (f∈[i,j,k,l]) := by
  simp only [key,Nat.testBit_or,Nat.testBit_two_pow,List.mem_cons,List.not_mem_nil,or_false,
    ←Fin.ext_iff]
  by_cases a : f=i <;> by_cases b : f=j <;> by_cases c : f=k <;> by_cases d : f=l <;> simp_all [eq_comm]

private theorem nonzero_bit : ∀ f : F, (65534:Nat).testBit f.val = decide (0<f.val) := by decide

private theorem as_four {α : Type} (xs : List α) (len : xs.length=4) :
    ∃ i j k l, xs=[i,j,k,l] := by
  cases xs with
  | nil => simp at len
  | cons i xs =>
    cases xs with
    | nil => simp at len
    | cons j xs =>
      cases xs with
      | nil => simp at len
      | cons k xs =>
        have one : xs.length=1 := by simpa using len
        obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
        exact ⟨i,j,k,l,rfl⟩

/-- Any four exceptional selectors contradict the common physical endpoint census.
The case split covers every ordered choice of four distinct nonzero selectors. -/
theorem exclude_four (p : Nat) (vs : List Vertex) (a : Admissible p vs)
    (four : (high vs).length+(near vs).length=4) : False := by
  let es := high vs ++ near vs
  have nz : (0:F)∉es := by simp [es,high,near]
  have nod : (finList 16).Nodup := by decide
  have nd : es.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nod.filter _,nod.filter _,?_⟩
    intro x hx y hy same
    obtain ⟨_,hh⟩ := List.mem_filter.mp hx
    obtain ⟨_,hn⟩ := List.mem_filter.mp hy
    have h1 : 34≤occupied vs x := (of_decide_eq_true hh).2
    have h2 : occupied vs y=33 := (of_decide_eq_true hn).2
    subst y
    omega
  let ordered := es.mergeSort (fun f g => decide (f≤g))
  have perm : ordered.Perm es := List.mergeSort_perm _ _
  obtain ⟨i,j,k,l,eq⟩ := as_four ordered (perm.length_eq.trans (by simpa [es] using four))
  have sort := List.pairwise_mergeSort (le:=fun f g : F => decide (f≤g))
    (by intro a b c ha hb; exact decide_eq_true (Fin.le_trans (of_decide_eq_true ha) (of_decide_eq_true hb)))
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Fin.le_total a b) es
  change ordered.Pairwise _ at sort
  have distinct := perm.nodup_iff.mpr nd
  have nz' : (0:F)∉ordered := fun h => nz (perm.mem_iff.mp h)
  rw [eq] at sort distinct nz'
  have ij : i≤j := of_decide_eq_true ((List.pairwise_cons.mp sort).1 j (by simp))
  have tail := (List.pairwise_cons.mp sort).2
  have jk : j≤k := of_decide_eq_true ((List.pairwise_cons.mp tail).1 k (by simp))
  have kl : k≤l := of_decide_eq_true ((List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 l (by simp))
  simp at distinct nz'
  have strict (x y : F) (le : x≤y) (ne : x≠y) : x<y :=
    Nat.lt_of_le_of_ne le (fun h => ne (Fin.ext h))
  have recEq := registered i (strict 0 i (Nat.zero_le _) nz'.1) j (strict _ _ ij distinct.1.1)
    k (strict _ _ jk distinct.2.1.1) l (strict _ _ kl distinct.2.2)
  apply sound p vs a (atFour i j k l) _ (choose_ok _)
  intro f h
  rw [low,recEq,Nat.testBit_xor,nonzero_bit,key_bit,←eq] at h
  have mem (x : F) : decide (x∈ordered) = decide (x∈es) := by simp [perm.mem_iff]
  rw [mem] at h
  have pos : 0<f.val := by
    apply Classical.byContradiction
    intro hz
    have zero : f=0 := Fin.ext (by omega)
    subst f
    simp [nz] at h
  have off : f∉es := by
    intro yes
    simp [pos,yes] at h
  refine ⟨pos,?_⟩
  have floor := a.floor f pos
  apply Classical.byContradiction
  intro fail
  by_cases large : 34≤occupied vs f
  · apply off
    apply List.mem_append_left
    exact List.mem_filter.mpr ⟨mem_finList _,decide_eq_true ⟨pos,large⟩⟩
  · apply off
    apply List.mem_append_right
    exact List.mem_filter.mpr ⟨mem_finList _,decide_eq_true ⟨pos,by omega⟩⟩

theorem only_five (p : Nat) (vs : List Vertex) (a : Admissible p vs) :
    p=38 ∧ vs.length=46 ∧ (high vs).length=3 ∧ (near vs).length=2 := by
  have blocked := exclude_four p vs a
  have q := a.profile
  simp only [Cap448Physical.joinedProfiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
  rcases q with h|h|h|h <;> obtain ⟨hp,_,hd,_,_,hh,hn⟩ := h
  all_goals first | exact ⟨hp,hd,hh,hn⟩ | exact (blocked (by omega)).elim

/-- The final numerical exclusion only needs the single five-exception profile. -/
theorem cost_ge_449_of_last (exclude : ∀ vs : List Vertex, Admissible 38 vs →
    vs.length=46 → (high vs).length=3 → (near vs).length=2 → False)
    (program : Matmul4x4.Spec.Program) (valid : Matmul4x4.Spec.ValidMatmul4x4 program) :
    449 ≤ program.cost := by
  apply cost_ge_449_of_exclusion _ program valid
  intro p vs a
  obtain ⟨rfl,hd,hh,hn⟩ := only_five p vs a
  exact exclude vs a hd hh hn

#print axioms cost_ge_449_of_last
#print axioms only_five
end Matmul4x4.Proofs.FourMaskOutcome
end

section
namespace Matmul4x4.Proofs.FiveOccupancyParity
open Pigeonhole MatchingEndpoints PhysicalEndpointCensus FourMaskSound

def base (f : F) := if f.val=0 then 0 else 32
def hiBit (vs : List Vertex) (f : F) := decide (0<f.val ∧ 34≤occupied vs f)
def nearBit (vs : List Vertex) (f : F) := decide (0<f.val ∧ occupied vs f=33)
def req (vs : List Vertex) (f : F) := base f+b2n (hiBit vs f)+b2n (hiBit vs f)+b2n (nearBit vs f)
def cap (es : Vertex) := if es.length=1 then 8 else 12

private theorem swap_weight (vs : List Vertex) (fs : List F) :
    sumList (fun es => weight (support es) fs) vs = sumList (occupied vs) fs := by
  have weight_eq (es : Vertex) : weight (support es) fs =
      sumList (fun f => b2n (es.any (visible f))) fs := by
    simp only [weight,support_at,GlobalEndpointBudget.count_indicator]
  simp only [weight_eq]
  rw [EndpointStarBudget.swap]
  change _ = sumList (fun f => (vs.filter (fun es => es.any (visible f))).length) fs
  simp only [GlobalEndpointBudget.count_indicator]

private theorem split_two {α : Type} (es : List α) (sz : es.length=2) : ∃ a b, es=[a,b] := by
  cases es with
  | nil => simp at sz
  | cons l es =>
    have ht : es.length=1 := by simpa using sz
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp ht
    exact ⟨l,j,rfl⟩

private theorem leaf_cap : ∀ t : F, weight (vmask t) (finList 16) ≤ 8 := by decide +kernel
private theorem pair_cap : ∀ t u : F, weight (vmask t ||| vmask u) (finList 16) ≤ 12 := by decide +kernel

private theorem vertex_ceiling (es : Vertex) (h : es.length=1 ∨ es.length=2) :
    weight (support es) (finList 16) ≤ cap es := by
  rcases h with h|h
  · obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp h
    simpa [support,cap] using leaf_cap l.1
  · obtain ⟨l,j,rfl⟩ := split_two es h
    simpa [support,cap] using pair_cap l.1 j.1

private theorem sum_cap (vs : List Vertex) : sumList cap vs + 4*leaves vs=12*vs.length := by
  induction vs with
  | nil => rfl
  | cons es vs ih =>
    by_cases h : es.length=1 <;> simp [sumList,cap,leaves,h] at ih ⊢ <;> omega

private theorem exact_of_total {α : Type} (xs : List α) (lo hi : α → Nat)
    (h : ∀ x∈xs, lo x ≤ hi x) (total : sumList hi xs ≤ sumList lo xs) :
    ∀ x∈xs, hi x=lo x := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    have head := h y (by simp)
    have tail := sumList_le lo hi xs (fun x hx => h x (List.mem_cons_of_mem y hx))
    simp only [sumList_cons] at total
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x; omega
    · exact ih (fun z hz => h z (List.mem_cons_of_mem y hz)) (by omega) x mem

private theorem req_le (vs : List Vertex) (a : Admissible 38 vs) (f : F) :
    req vs f ≤ occupied vs f := by
  by_cases z : f.val=0
  · simp [req,base,hiBit,nearBit,z,b2n]
  have pos : 0<f.val := by omega
  have floor := a.floor f pos
  by_cases h : 34≤occupied vs f <;> by_cases n : occupied vs f=33 <;>
    simp [req,base,hiBit,nearBit,z,pos,h,n,b2n] <;> omega

private theorem occupancy (vs : List Vertex) (a : Admissible 38 vs) (nv : vs.length=46)
    (nh : (high vs).length=3) (nn : (near vs).length=2) : ∀ f : F, occupied vs f = req vs f := by
  have leaf := a.leaf_count
  have capsum := sum_cap vs
  have upper := sumList_le (fun es => weight (support es) (finList 16)) cap vs
    (fun es hm => vertex_ceiling es (a.shape es hm).1)
  rw [swap_weight] at upper
  have fixed : sumList base (finList 16)=480 := by decide
  have H : sumList (fun f => b2n (hiBit vs f)) (finList 16) = (high vs).length :=
    GlobalEndpointBudget.count_indicator _ _
  have N : sumList (fun f => b2n (nearBit vs f)) (finList 16) = (near vs).length :=
    GlobalEndpointBudget.count_indicator _ _
  have total : sumList (req vs) (finList 16)=488 := by
    change sumList (fun f => base f + b2n (hiBit vs f) + b2n (hiBit vs f) + b2n (nearBit vs f)) _=_
    rw [sumList_add,sumList_add,sumList_add,fixed,H,N,nh,nn]
  exact fun f => exact_of_total (finList 16) (req vs) (occupied vs) (fun g _ => req_le vs a g)
    (by omega) f (mem_finList f)

def half (i : Fin 4) := (finList 16).filter (fun f => f.val.testBit i.val)

/-- On any bit half, the union of one or two linear tag supports has even size. -/
private theorem even_leaf : ∀ (i : Fin 4) (t : F), weight (vmask t) (half i)%2=0 := by decide +kernel
private theorem even_pair : ∀ (i : Fin 4) (t u : F), weight (vmask t ||| vmask u) (half i)%2=0 := by
  set_option maxRecDepth 16384 in decide +kernel

private theorem sum_mod {α : Type} (xs : List α) (u v : α → Nat)
    (h : ∀ x∈xs, u x%2=v x%2) : sumList u xs%2 = sumList v xs%2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    simp only [sumList_cons]; omega

theorem half_even (vs : List Vertex) (a : Admissible 38 vs) (i : Fin 4) :
    sumList (occupied vs) (half i)%2=0 := by
  rw [←swap_weight]
  have sm := sum_mod vs (fun es => weight (support es) (half i)) (fun _ => 0) (by
    intro es hm
    rcases (a.shape es hm).1 with h|h
    · obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp h
      simpa [support] using even_leaf i l.1
    · obtain ⟨l,j,rfl⟩ := split_two es h
      simpa [support] using even_pair i l.1 j.1)
  simpa [sumList_const] using sm

theorem odd_iff_near (vs : List Vertex) (a : Admissible 38 vs) (nv : vs.length=46)
    (nh : (high vs).length=3) (nn : (near vs).length=2) (f : F) :
    occupied vs f % 2 = b2n (nearBit vs f) % 2 := by
  rw [occupancy vs a nv nh nn f]
  unfold req
  have evenBase : base f % 2=0 := by unfold base; split <;> decide
  omega

private theorem distinguish : ∀ (f g : F), f≠g → ∃ i : Fin 4, f.val.testBit i.val ≠ g.val.testBit i.val := by decide

theorem no_five (vs : List Vertex) (a : Admissible 38 vs) (nv : vs.length=46)
    (nh : (high vs).length=3) (nn : (near vs).length=2) : False := by
  obtain ⟨f,g,h⟩ := split_two (near vs) nn
  have nod : (finList 16).Nodup := by decide
  have nd : (near vs).Nodup := nod.filter _
  rw [h] at nd
  have fg : f≠g := by simpa using nd
  obtain ⟨i,sep⟩ := distinguish f g fg
  have even := half_even vs a i
  have parity := sum_mod (half i) (occupied vs) (fun x => b2n (nearBit vs x)) (fun x _ => odd_iff_near vs a nv nh nn x)
  rw [GlobalEndpointBudget.count_indicator] at parity
  have order : (half i).filter (nearBit vs) = (near vs).filter (fun f => f.val.testBit i.val) := by
    unfold half near nearBit
    simp only [List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  rw [order,h] at parity
  cases hf : f.val.testBit i.val <;> cases hg : g.val.testBit i.val <;> simp_all

#print axioms no_five
end Matmul4x4.Proofs.FiveOccupancyParity
end
