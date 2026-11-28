import Matmul4x4.Proofs.H1738Physical
import Matmul4x4.Proofs.SaturatedLeafRows

namespace Matmul4x4.Proofs.H1738Rows
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open GlobalEndpointBudget MatchingEndpoints DirectionInventory PhysicalPointLines H1738Physical

abbrev Pair := Label × Label

def ordered (a b : Label) : Pair :=
  if a.1.val < b.1.val then (a,b) else (b,a)

def singletonKey : List Label → Option Label
  | [a] => some a
  | _ => none

def pairKey : List Label → Option Pair
  | [a,b] => some (ordered a b)
  | _ => none

def lineOf (p : Pair) : Nat :=
  let t := p.1.1
  let u := p.2.1
  2^t.val ||| 2^u.val ||| 2^(xorTag t u).val

def allowedPair (p : Pair) : Prop :=
  p.1.1.val < p.2.1.val ∧ pairOK p.1 p.2

private theorem ordered_ok {a b : Label} (h : pairOK a b) : allowedPair (ordered a b) := by
  unfold ordered
  split
  · rename_i lt
    exact ⟨lt,h⟩
  · rename_i nlt
    have ne : a.1.val ≠ b.1.val := fun e => h.2.2.1 (Fin.ext e)
    exact ⟨by change b.1.val < a.1.val; omega, h.2.1,h.1,Ne.symm h.2.2.1,
      fun f hf => by rw [bxor_comm, Bool.or_comm]; exact h.2.2.2 f hf⟩

structure Catalogue where
  singles : List Label
  pairs : List Pair
  edges : List Label
  lines : List Nat
  single_nd : singles.Nodup
  pair_nd : pairs.Nodup
  edge_nd : edges.Nodup
  line_nd : lines.Nodup
  single_all : ∀ a, singletonOK a → a ∈ singles
  pair_all : ∀ p, allowedPair p → p ∈ pairs
  edge_single : ∀ a ∈ singles, a ∈ edges
  edge_pair : ∀ p ∈ pairs, p.1 ∈ edges ∧ p.2 ∈ edges
  line_pair : ∀ p ∈ pairs, lineOf p ∈ lines

def leafWeight (t : F) (a : Label) := b2n (a.1 == t)
def thirdWeight (t : F) (p : Pair) := b2n (xorTag p.1.1 p.2.1 == t)
def lineWeight (t : F) (l : Nat) := b2n (l.testBit t.val)
def stubWeight (a : Label) (p : Pair) := b2n (p.1 == a) + b2n (p.2 == a)

private theorem line_bit : ∀ a b t : F,
    (2^a.val ||| 2^b.val ||| 2^(xorTag a b).val : Nat).testBit t.val =
    ((a==t) || (b==t) || (xorTag a b==t)) := by
  set_option maxRecDepth 16000 in decide +kernel

private theorem xor_swap : ∀ a b : F, xorTag a b = xorTag b a := by decide +kernel

private theorem lineWeight_ordered (a b : Label) (t : F) :
    lineWeight t (lineOf (ordered a b)) =
      b2n ((a.1==t) || (b.1==t) || (xorTag a.1 b.1==t)) := by
  unfold ordered
  split <;> simp only [lineWeight,lineOf,line_bit]
  rw [Bool.or_comm (b.1==t) (a.1==t),xor_swap b.1 a.1]

private theorem thirdWeight_ordered (a b : Label) (t : F) :
    thirdWeight t (ordered a b) = b2n (xorTag a.1 b.1==t) := by
  unfold ordered
  split <;> simp [thirdWeight,xor_swap b.1 a.1]

private theorem stubWeight_ordered (a b l : Label) :
    stubWeight l (ordered a b) = b2n (a==l) + b2n (b==l) := by
  unfold ordered
  split <;> simp [stubWeight,Nat.add_comm]

private theorem map_sum {α β : Type} (xs : List α) (f : α → β) (w : β → Nat) :
    sumList w (xs.map f) = sumList (fun x => w (f x)) xs := by
  induction xs <;> simp [sumList, *]

private theorem count_at {α : Type} [DecidableEq α] (ks : List α) (nd : ks.Nodup)
    (k : α) (hk : k ∈ ks) (w : α → Nat) :
    sumList (fun x => if k == x then w x else 0) ks = w k := by
  have eq : (fun x => if k == x then w x else 0) =
      (fun x => w k * b2n (x == k)) := by
    funext x
    by_cases e : k=x
    · subst x; simp [b2n]
    · simp [e,Ne.symm e,b2n]
  rw [eq]
  have factor (xs : List α) :
      sumList (fun x => w k * b2n (x == k)) xs =
        w k * sumList (fun x => b2n (x == k)) xs := by
    induction xs <;> simp [sumList,Nat.mul_add, *]
  rw [factor,count_indicator,←List.count_eq_length_filter,
      List.nodup_iff_count_of_mem.mp nd _ hk,Nat.mul_one]

private theorem histogram {α : Type} [DecidableEq α] (ks xs : List α) (nd : ks.Nodup)
    (contains : ∀ x ∈ xs, x ∈ ks) (w : α → Nat) :
    sumList (fun k => w k * xs.count k) ks = sumList w xs := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih =>
    simp only [List.count_cons,Nat.mul_add,sumList_add,sumList_cons]
    rw [ih (fun y hy => contains y (.tail _ hy))]
    have eq : (fun k => w k * (if x==k then 1 else 0)) =
        (fun k => if x==k then w k else 0) := by
      funext k
      cases x==k <;> simp
    rw [eq,count_at ks nd x (contains x (.head _)),Nat.add_comm]

private theorem reindex {α β : Type} (xs : List α) (key : α → Option β) (w : β → Nat) :
    sumList w (xs.filterMap key) = sumList (fun x => ((key x).map w).getD 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons,sumList_cons]
                    cases key x <;> simp [sumList_cons,ih]

private theorem count_cons_eq {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    xs.count a = sumList (fun x => b2n (x==a)) xs := by
  rw [List.count_eq_length_filter,count_indicator]

/-- All structural integer rows of the certificate, before assigning serial variable
indices. The optional global edge row and all rank and checksum rows are omitted. -/
structure Counts (C : Catalogue) where
  L : Label → Nat
  Y : Pair → Nat
  N : Nat → Nat
  E : Label → Nat
  leaf_total : sumList L C.singles = 30
  pair_total : sumList Y C.pairs = 21
  line_count : ∀ l ∈ C.lines, N l = sumList (fun p => b2n (lineOf p==l) * Y p) C.pairs
  stub : ∀ a, L a + sumList (fun p => stubWeight a p * Y p) C.pairs = 2*E a
  point_line : ∀ t : F, 0<t.val →
    2*sumList (fun a => leafWeight t a * L a) C.singles +
      sumList (fun l => lineWeight t l * N l) C.lines = target t
  point_edge : ∀ t : F, 0<t.val →
    2*sumList (fun a => leafWeight t a * E a) C.edges +
      sumList (fun a => leafWeight t a * L a) C.singles +
      sumList (fun p => thirdWeight t p * Y p) C.pairs = target t

private theorem sum_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : sumList f xs = sumList g xs :=
  Nat.le_antisymm (sumList_le _ _ _ (fun x hx => Nat.le_of_eq (h x hx)))
    (sumList_le _ _ _ (fun x hx => Nat.le_of_eq (h x hx).symm))

private theorem count_tag (rs : List Row) (t : F) :
    sumList (leafWeight t) (rs.map label) = (rs.filter (fun r => r.tag == t)).length := by
  rw [map_sum, ← count_indicator]
  rfl

variable [DecidableEq LinVec]

theorem occupancy_eq (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) (f : F) :
    occupancy (ks.map (fun k => (ends rs k).map Prod.fst)) f = (active rs f ks).length := by
  simp only [occupancy,map_sum,tags_eq,active,active_filter ks _ nd,count_indicator,tags]

/-- A single graph supplies the variables for all structural rows. Coordinates
are multiplicities of physical labels, unordered pairs and their lines. -/
theorem counts (C : Catalogue) (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (products : rs.length = 36) (directions : ks.length = 51)
    (physical : Stars rs ks) : Nonempty (Counts C) := by
  let vs := ks.map (ends rs)
  let singles := vs.filterMap singletonKey
  let pairs := vs.filterMap pairKey
  let edges := rs.map label
  let lines := pairs.map lineOf
  have opts (es : List Label) (h : es ∈ vs) :
      (∃ a, singletonOK a ∧ es = [a]) ∨ (∃ a b, pairOK a b ∧ es = [a,b]) := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact physical.options k hk
  have shape (es : List Label) (h : es ∈ vs) : es.length = 1 ∨ es.length = 2 := by
    rcases opts es h with ⟨a,_,rfl⟩ | ⟨a,b,_,rfl⟩ <;> simp
  have single_mem (a : Label) (h : a ∈ singles) : a ∈ C.singles := by
    obtain ⟨es,he,eq⟩ := List.mem_filterMap.mp h
    rcases opts es he with ⟨x,hx,rfl⟩ | ⟨x,y,_,rfl⟩
    · cases eq
      exact C.single_all _ hx
    · contradiction
  have pair_mem (p : Pair) (h : p ∈ pairs) : p ∈ C.pairs := by
    obtain ⟨es,he,eq⟩ := List.mem_filterMap.mp h
    rcases opts es he with ⟨x,_,rfl⟩ | ⟨x,y,hxy,rfl⟩
    · contradiction
    · cases eq
      exact C.pair_all _ (ordered_ok hxy)
  have line_mem (l : Nat) (h : l ∈ lines) : l ∈ C.lines := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact C.line_pair p (pair_mem p hp)
  have edge_mem (a : Label) (h : a ∈ edges) : a ∈ C.edges := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hk := (cover r hr).1
    have hit : label r ∈ ends rs r.u := by
      apply List.mem_append_left
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,by simp⟩)
    rcases physical.options r.u hk with ⟨x,hx,e⟩ | ⟨x,y,hxy,e⟩
    · rw [e] at hit
      have eq : label r = x := by simpa using hit
      rw [eq]
      exact C.edge_single x (C.single_all x hx)
    · rw [e] at hit
      have members := C.edge_pair _ (C.pair_all _ (ordered_ok hxy))
      have both : x ∈ C.edges ∧ y ∈ C.edges := by
        unfold ordered at members
        split at members
        · exact members
        · exact members.symm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with h | h <;> rw [h]
      exact both.1
      exact both.2
  have Hs := histogram C.singles singles C.single_nd single_mem
  have Hp := histogram C.pairs pairs C.pair_nd pair_mem
  have Hl := histogram C.lines lines C.line_nd line_mem
  have He := histogram C.edges edges C.edge_nd edge_mem
  have addCount : singles.length + pairs.length = vs.length := by
    have eq := sum_congr vs (fun es => ((singletonKey es).map (fun _ => 1)).getD 0 +
      ((pairKey es).map (fun _ => 1)).getD 0) (fun _ => 1) (by
      intro es h
      rcases opts es h with ⟨a,_,rfl⟩ | ⟨a,b,_,rfl⟩ <;> rfl)
    simpa only [sumList_add,←reindex,sumList_const,Nat.one_mul] using eq
  have endCount : singles.length + 2*pairs.length = 2*rs.length := by
    have eq := sum_congr vs (fun es => ((singletonKey es).map (fun _ => 1)).getD 0 +
      ((pairKey es).map (fun _ => 2)).getD 0) List.length (by
      intro es h
      rcases opts es h with ⟨a,_,rfl⟩ | ⟨a,b,_,rfl⟩ <;> rfl)
    have total : sumList List.length vs = 2*rs.length := by
      rw [show vs = ks.map (ends rs) from rfl, map_sum]
      simp only [length_eq,ContractedEndpointBudget.degree,degree_total ks rs nd cover]
    simpa only [sumList_add,←reindex,sumList_const,Nat.one_mul,total] using eq
  have nv : vs.length = 51 := by simpa [vs] using directions
  refine ⟨⟨singles.count, pairs.count, lines.count, edges.count, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := Hs (fun _ => 1)
    simp only [Nat.one_mul,sumList_const] at h
    omega
  · have h := Hp (fun _ => 1)
    simp only [Nat.one_mul,sumList_const] at h
    omega
  · intro l _
    rw [Hp, count_cons_eq, map_sum]
  · intro a
    rw [count_cons_eq singles a,Hp,reindex,reindex,List.count_eq_length_filter]
    simp only [edges,List.filter_map,List.length_map]
    have l := sum_congr vs (fun es => ((singletonKey es).map (fun x => b2n (x==a))).getD 0) (singletonHits (fun x => x==a)) (by
      intro es he
      rcases opts es he with ⟨x,_,rfl⟩ | ⟨x,y,_,rfl⟩
      · simp only [singletonKey,Option.map_some,Option.getD_some,singletonHits,List.length_cons,
          List.length_nil,ite_true, List.filter_cons,List.filter_nil]
        cases x==a <;> rfl
      · rfl)
    have n := sum_congr vs (fun es => ((pairKey es).map (stubWeight a)).getD 0) (pairHits (fun x => x==a)) (by
      intro es he
      rcases opts es he with ⟨x,_,rfl⟩ | ⟨x,y,_,rfl⟩
      · rfl
      · change stubWeight a (ordered x y) = ([x,y].filter (fun l => l==a)).length
        rw [stubWeight_ordered, ←count_indicator]
        rfl)
    rw [l,n]
    exact stub_balance rs ks nd cover vs rfl shape (fun x => x==a)
  · intro t ht
    rw [Hs,Hl,map_sum,reindex,reindex]
    let ts := ks.map (fun k => (ends rs k).map Prod.fst)
    have inv := PhysicalPointLines.physical rs ks nd cover ts rfl
      (fun es he => by
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
        simpa using shape (ends rs k) (List.mem_map_of_mem hk))
      (fun f => (occupancy_eq rs ks nd f).trans (physical.spectrum f)) t ht
    have tag_map : ts = vs.map (List.map Prod.fst) := by simp [ts,vs,List.map_map]
    simp only [tag_map,map_sum] at inv
    have l := sum_congr vs (fun es => ((singletonKey es).map (leafWeight t)).getD 0) (fun es => leaf t (es.map Prod.fst)) (by
      intro es he
      rcases opts es he with ⟨a,_,rfl⟩ | ⟨a,b,_,rfl⟩ <;> rfl)
    have n := sum_congr vs (fun es => ((pairKey es).map (fun p => lineWeight t (lineOf p))).getD 0) (fun es => line t (es.map Prod.fst)) (by
      intro es he
      rcases opts es he with ⟨a,_,rfl⟩ | ⟨a,b,h,rfl⟩
      · rfl
      · exact (lineWeight_ordered a b t).trans
          (line_membership _ _ _ h.1 h.2.1 h.2.2.1).symm)
    rw [l,n]
    exact inv.1
  · intro t ht
    rw [He,Hs,Hp,reindex,reindex,count_tag]
    let ts := ks.map (fun k => (ends rs k).map Prod.fst)
    have inv := PhysicalPointLines.physical rs ks nd cover ts rfl
      (fun es he => by
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
        simpa using shape (ends rs k) (List.mem_map_of_mem hk))
      (fun f => (occupancy_eq rs ks nd f).trans (physical.spectrum f)) t ht
    have tag_map : ts = vs.map (List.map Prod.fst) := by simp [ts,vs,List.map_map]
    simp only [tag_map,map_sum] at inv
    have l := sum_congr vs (fun es => ((singletonKey es).map (leafWeight t)).getD 0) (fun es => leaf t (es.map Prod.fst)) (by
      intro es he
      rcases opts es he with ⟨a,_,rfl⟩ | ⟨a,b,_,rfl⟩ <;> rfl)
    have n := sum_congr vs (fun es => ((pairKey es).map (thirdWeight t)).getD 0) (fun es => third t (es.map Prod.fst)) (by
      intro es he
      rcases opts es he with ⟨a,_,rfl⟩ | ⟨a,b,_,rfl⟩
      · rfl
      · exact thirdWeight_ordered a b t)
    rw [l,n]
    exact inv.2

omit [DecidableEq LinVec] in
private theorem term_le_sum {α : Type} (xs : List α) (w : α → Nat)
    (x : α) (hx : x ∈ xs) : w x ≤ sumList w xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [sumList_cons]
    rcases List.mem_cons.mp hx with e | h
    · subst y; omega
    · have := ih h
      omega

omit [DecidableEq LinVec] in
/-- The box bounds follow from the same nonnegative inventory rows. -/
theorem box (C : Catalogue) (v : Counts C) :
    (∀ a ∈ C.singles, 0 < a.1.val → v.L a ≤ target a.1 / 2) ∧
    (∀ a ∈ C.edges, 0 < a.1.val → v.E a ≤ target a.1 / 2) ∧
    (∀ l ∈ C.lines, ∀ t : F, 0 < t.val → l.testBit t.val = true → v.N l ≤ target t) ∧
    (∀ p ∈ C.pairs, ∀ t : F, 0 < t.val →
      (lineOf p).testBit t.val = true → v.Y p ≤ target t) := by
  have lineBound (l : Nat) (hl : l ∈ C.lines) (t : F) (ht : 0 < t.val)
      (bit : l.testBit t.val = true) : v.N l ≤ target t := by
    have h := term_le_sum C.lines (fun j => lineWeight t j * v.N j) l hl
    have h' : v.N l ≤ sumList (fun j => lineWeight t j * v.N j) C.lines := by
      simpa [lineWeight,bit,b2n] using h
    have := v.point_line t ht
    omega
  refine ⟨?_,?_,lineBound,?_⟩
  · intro a ha ht
    have h := term_le_sum C.singles (fun j => leafWeight a.1 j * v.L j) a ha
    have one : leafWeight a.1 a = 1 := by simp [leafWeight,b2n]
    rw [one,Nat.one_mul] at h
    have eq := v.point_line a.1 ht
    omega
  · intro a ha ht
    have h := term_le_sum C.edges (fun j => leafWeight a.1 j * v.E j) a ha
    have one : leafWeight a.1 a = 1 := by simp [leafWeight,b2n]
    rw [one,Nat.one_mul] at h
    have eq := v.point_edge a.1 ht
    omega
  · intro p hp t ht hb
    have hl := C.line_pair p hp
    have h := term_le_sum C.pairs (fun j => b2n (lineOf j==lineOf p) * v.Y j) p hp
    have h' : v.Y p ≤ sumList (fun j => b2n (lineOf j==lineOf p) * v.Y j) C.pairs := by
      simpa [b2n] using h
    rw [←v.line_count _ hl] at h'
    exact Nat.le_trans h' (lineBound _ hl _ ht hb)

open Matmul4x4.Spec in
/-- The trace provides the ordered tagged products. A profile hypothesis on
that same graph supplies the catalogue witness. -/
theorem program (C : Catalogue) (p : Program) (valid : ValidMatmul4x4 p)
    (profile : ∀ (rs : List Row) (ks : List LinVec),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs →
      (∀ f, selected f rs = omegaMat4 (f16Mat f)) →
      ks.Nodup → ks.length = SaturatedLeafRows.distinctCount rs Row.u Row.v →
      (∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) →
      rs.length = 36 ∧ ks.length = 51 ∧
      (∀ f : F, (1738 : Nat).testBit f.val = true → 34 ≤ (active rs f ks).length)) :
    Nonempty (Counts C) := by
  obtain ⟨rs,trace,forms,_⟩ := AllLeafFailures.program_double_count p valid
  obtain ⟨ks,nd,distinct,cover,_⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  obtain ⟨products,directions,major⟩ := profile rs ks trace forms nd distinct cover
  exact counts C rs ks nd cover products directions
    (stars rs ks nd cover forms products directions major)

#print axioms box
#print axioms program

#print axioms counts

end Matmul4x4.Proofs.H1738Rows
