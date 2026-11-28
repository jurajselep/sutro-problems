import Matmul4x4.Proofs.SharedImageLeaf
import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.TaggedAdjacency
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf

/-- Each column is a particular physical operand direction, in the supplied ordering. -/
def directions (ks : List LinVec) : Matrix 32 ks.length := fun i j => ks.get j i

private def outer {n : Nat} (u v : Cube n) : Matrix n n := fun i j => u i && v j

private def plus {n m : Nat} (A B : Matrix n m) : Matrix n m :=
  fun i j => bxor (A i j) (B i j)

private def compress {n : Nat} (X : Matrix 32 n) (A : Matrix n n) :=
  mul X (mul A (transpose X))

private theorem compress_outer {n : Nat} (X : Matrix 32 n) (u v : Cube n) :
    compress X (outer u v) = outer (act X u) (act X v) := by
  funext i j
  have row (k : Fin n) : mul (outer u v) (transpose X) k j = (act X v j && u k) := by
    unfold mul outer transpose act
    rw [← parity_and]
    apply parity_congr
    intro l _
    cases u k <;> cases v l <;> cases X j l <;> rfl
  unfold compress mul outer
  change parity _ (fun k => X i k && mul (outer u v) (transpose X) k j) = _
  simp only [row]
  rw [show (act X u i && act X v j) = parity (finList n) (fun k => (X i k && u k) && act X v j)
    from (parity_and _ _ _).symm]
  apply parity_congr
  intro k _
  cases X i k <;> cases u k <;> cases act X v j <;> rfl

private theorem compress_plus {n : Nat} (X : Matrix 32 n) (A B : Matrix n n) :
    compress X (plus A B) = plus (compress X A) (compress X B) := by
  funext i j
  simp only [compress, mul, plus, bxor_and_distrib_right, parity_xor, and_bxor_distrib_left]

private theorem compress_zero {n : Nat} (X : Matrix 32 n) :
    compress X (fun _ _ => false) = qZero := by
  funext i j
  simp [compress, mul, qZero]

private theorem fin_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj
    · exact List.pairwise_map.mpr (ih.imp (fun hxy he => hxy (Fin.succ_inj.mp he)))

private theorem single_sum {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (a : α) (x : α → Bool) :
    parity xs (fun t => decide (a=t) && x t) = (decide (a∈xs) && x a) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp hn).2]
    by_cases h : a=t
    · subst t
      simp [(List.nodup_cons.mp hn).1,bxor_false]
    · simp [h,false_bxor]

variable [DecidableEq LinVec]

/-- First occurrence gives one slot for each direction even if the cover repeats it. -/
def position (ks : List LinVec) (u : LinVec) : Cube ks.length :=
  fun t => ks.idxOf u == t.val

theorem recover_direction (ks : List LinVec) (u : LinVec) (h : u ∈ ks) :
    act (directions ks) (position ks u) = u := by
  let a : Fin ks.length := ⟨ks.idxOf u, List.idxOf_lt_length_iff.mpr h⟩
  funext i
  unfold act
  calc
    _ = parity (finList ks.length) (fun t => decide (a=t) && directions ks i t) := by
      apply parity_congr
      intro t _
      rw [Bool.and_comm]
      change ((a.val==t.val) && _) = _
      rw [Bool.beq_eq_decide_eq]
      have e : (a.val=t.val) = (a=t) := propext ⟨Fin.ext, congrArg Fin.val⟩
      simp only [e]
    _ = directions ks i a := by
      simpa [mem_finList] using single_sum (finList ks.length) (fin_nodup _) a (directions ks i)
    _ = u i := congrFun (List.getElem_idxOf a.isLt) i

/-- The alternating adjacency contribution of one undirected physical product. -/
def edge (ks : List LinVec) (u v : LinVec) : Matrix ks.length ks.length :=
  plus (outer (position ks u) (position ks v)) (outer (position ks v) (position ks u))

theorem edge_factorization (ks : List LinVec) (u v : LinVec) (hu : u ∈ ks) (hv : v ∈ ks) :
    mul (directions ks) (mul (edge ks u v) (transpose (directions ks))) = wedge u v := by
  change compress _ (plus _ _) = _
  rw [compress_plus, compress_outer, compress_outer, recover_direction ks u hu,
    recover_direction ks v hv]
  funext i j
  simp only [plus,outer,wedge, Bool.and_comm (v i) (u j)]

/-- Parallel edges add modulo two; a loop contributes the zero matrix. -/
def adjacency (ks : List LinVec) (f : Fin 16) : List Row → Matrix ks.length ks.length
  | [] => fun _ _ => false
  | r :: rs => if charBit f r.tag then plus (edge ks r.u r.v) (adjacency ks f rs)
               else adjacency ks f rs

/-- The same direction matrix works for all characters whose selected operands lie in the cover. -/
theorem factorization (rs : List Row) (f : Fin 16) (ks : List LinVec)
    (cover : ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks) :
    mul (directions ks) (mul (adjacency ks f rs) (transpose (directions ks))) = selected f rs := by
  change compress _ _ = _
  induction rs with
  | nil => exact compress_zero _
  | cons r rs ih =>
    have tail := ih (fun s hs => cover s (List.Mem.tail _ hs))
    cases h : charBit f r.tag with
    | false => simpa [selected,adjacency,h] using tail
    | true =>
      obtain ⟨hu,hv⟩ := cover r (List.Mem.head _) h
      simp only [selected,adjacency,h,ite_true]
      rw [compress_plus,tail]
      change plus (mul _ (mul (edge _ _ _) _)) _ = _
      rw [edge_factorization ks r.u r.v hu hv]
      rfl

/-- A valid program supplies one tagging of its exact physical products, independent of the
character and the chosen endpoint enumeration. -/
theorem program_factorization (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (f : Fin 16) (ks : List LinVec),
        (∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks) →
        mul (directions ks) (mul (adjacency ks f rs) (transpose (directions ks))) =
          omegaMat4 (f16Mat f) := by
  obtain ⟨_, _, _, m, c, hr, hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun f ks hk => (factorization rs f ks hk).trans (he f)⟩



/-- The physical operand occurrences used by the incidence counter. -/
def occurrences (rs : List Row) :=
  rs.map (fun r => (r.u,r.tag)) ++ rs.map (fun r => (r.v,r.tag))

/-- Restriction of a shared operand list to the directions active for one character. -/
def active (rs : List Row) (f : Fin 16) (ks : List LinVec) :=
  CharacterCount.activeKeys charBit f ks (occurrences rs)

theorem active_cover (rs : List Row) (f : Fin 16) (ks : List LinVec)
    (hk : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) :
    ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ active rs f ks ∧ r.v ∈ active rs f ks := by
  intro r hr hbit
  obtain ⟨hu,hv⟩ := hk r hr
  exact ⟨CharacterCount.mem_activeKeys charBit f ks (occurrences rs) r.u r.tag hu
    (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) hbit,
    CharacterCount.mem_activeKeys charBit f ks (occurrences rs) r.v r.tag hv
    (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) hbit⟩

theorem program_active_factorization (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), (∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) → ∀ f : Fin 16,
        let as := active rs f ks
        mul (directions as) (mul (adjacency as f rs) (transpose (directions as))) =
          omegaMat4 (f16Mat f) := by
  obtain ⟨rs,hp,hf⟩ := program_factorization p hv
  exact ⟨rs,hp,fun ks hk f => hf f _ (active_cover rs f ks hk)⟩

/-- The adjacency bit is the parity of the selected, oriented endpoint incidences. -/
theorem adjacency_entry (ks : List LinVec) (f : Fin 16) (rs : List Row)
    (i j : Fin ks.length) : adjacency ks f rs i j =
      parity rs (fun r => charBit f r.tag && edge ks r.u r.v i j) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : charBit f r.tag <;> simp [adjacency, h, plus, ih, false_bxor]

theorem symmetric (ks : List LinVec) (f : Fin 16) (rs : List Row)
    (i j : Fin ks.length) : adjacency ks f rs i j = adjacency ks f rs j i := by
  rw [adjacency_entry, adjacency_entry]
  apply parity_congr
  intro r _
  unfold edge plus outer
  rw [Bool.and_comm (position ks r.u i) (position ks r.v j),
    Bool.and_comm (position ks r.v i) (position ks r.u j), bxor_comm]

theorem diagonal_zero (ks : List LinVec) (f : Fin 16) (rs : List Row)
    (i : Fin ks.length) : adjacency ks f rs i i = false := by
  rw [adjacency_entry]
  calc
    _ = parity rs (fun _ => false) := by
      apply parity_congr
      intro r _
      simp only [edge,plus,outer,Bool.and_comm (position ks r.v i) (position ks r.u i),
        bxor_self, Bool.and_false]
    _ = false := parity_false _

/-- The column used to represent a covered physical direction. -/
def index (ks : List LinVec) (u : LinVec) (hu : u ∈ ks) : Fin ks.length :=
  ⟨ks.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩

theorem direction_index (ks : List LinVec) (u : LinVec) (hu : u ∈ ks) :
    (fun i => directions ks i (index ks u hu)) = u :=
  List.getElem_idxOf (index ks u hu).isLt

theorem position_index (ks : List LinVec) (u x : LinVec) (hx : x ∈ ks) :
    position ks u (index ks x hx) = decide (u=x) := by
  by_cases h : u=x
  · subst u
    simp [position,index]
  · have hn : ks.idxOf u ≠ ks.idxOf x := by
      intro eq
      have hu : ks.idxOf u < ks.length := eq ▸ (List.idxOf_lt_length_iff.mpr hx)
      exact h ((List.getElem_idxOf hu).symm.trans (by simpa only [eq] using
        (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx))))
    simp [position,index,hn,h]

omit [DecidableEq LinVec] in
private theorem parity_append {α : Type} (pre post : List α) (fn : α → Bool) :
    parity (pre++post) fn = bxor (parity pre fn) (parity post fn) := by
  induction pre with
  | nil => simp [false_bxor]
  | cons r pre ih => simp [ih, bxor_assoc]

/-- A selected product alone at a given endpoint makes that graph row the unit row at
its other endpoint. Other unselected products can use the endpoint freely. -/
theorem physical_leaf_row (ks : List LinVec) (f : Fin 16) (pre : List Row)
    (r : Row) (post : List Row) (x y : LinVec) (hx : x ∈ ks) (hy : y ∈ ks)
    (hne : x ≠ y) (lit : charBit f r.tag = true)
    (orientation : (r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x))
    (alone : ∀ s ∈ pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x) :
    ∀ j, adjacency ks f (pre ++ r::post) (index ks x hx) j = (index ks y hy == j) := by
  intro j
  let bit := fun s : Row => charBit f s.tag && edge ks s.u s.v (index ks x hx) j
  have off (s) (hs : s∈pre++post) : bit s=false := by
    cases h : charBit f s.tag with
    | false => simp [bit,h]
    | true =>
      obtain ⟨hu,hv⟩ := alone s hs h
      simp [bit,edge,plus,outer,h,position_index,hu,hv,false_bxor]
  have clear (xs : List Row) (sub : xs ⊆ pre++post) : parity xs bit=false :=
    (parity_congr xs (fun s hs => off s (sub hs))).trans (parity_false xs)
  have e : position ks y j = (index ks y hy == j) := rfl
  have hit : bit r = (index ks y hy == j) := by
    rcases orientation with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
      simp [bit,lit,edge,plus,outer,hu,hv,position_index,Ne.symm hne,e,false_bxor,bxor_false]
  rw [adjacency_entry]
  change parity (pre ++ r::post) bit=_
  rw [parity_append, parity_cons, clear pre (fun _ hm => List.mem_append_left _ hm),
    clear post (fun _ hm => List.mem_append_right _ hm), hit, bxor_false, false_bxor]



/-- This entry formula identifies the graph in physical coordinates for any two covered
vectors, even when the list representing the cover has repetitions. -/
theorem physical_entry (ks : List LinVec) (f : Fin 16) (rs : List Row)
    (x y : LinVec) (hx : x∈ks) (hy : y∈ks) :
    adjacency ks f rs (index ks x hx) (index ks y hy) = parity rs (fun r =>
      charBit f r.tag && bxor (decide (r.u=x) && decide (r.v=y))
        (decide (r.v=x) && decide (r.u=y))) := by
  simp only [adjacency_entry, edge, plus, outer, position_index]

omit [DecidableEq LinVec] in
private theorem leaf33 {n : Nat} (len : n=33) (f : Fin 16) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n) (w : Cube n) (pivot i j : Fin n)
    (hw : w pivot=true) (hz : act (transpose M) w = fun _ => false)
    (hm : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f))
    (hleaf : ∀ k, M i k = (j==k)) (hbit : w i=false) :
    InverseLeaf.pairing (fun k => X k j)
      (applyForm (invForm f) (fun k => X k i)) = true := by
  subst n
  exact leaf_of_character f hf M X w pivot i j hw hz hm hleaf hbit

/-- At 33 covered active directions, a missed inverse pairing at a selected degree-one
physical endpoint forces that endpoint into the support of every nonzero left-null vector. -/
theorem failed_leaf_in_kernel_support (ks : List LinVec) (len : ks.length=33)
    (f : Fin 16) (hf : 0<f.val) (pre : List Row) (r : Row) (post : List Row)
    (x y : LinVec) (hx : x∈ks) (hy : y∈ks) (hne : x≠y)
    (lit : charBit f r.tag=true)
    (orientation : (r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x))
    (alone : ∀ s∈pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x)
    (he : selected f (pre++r::post) = omegaMat4 (f16Mat f))
    (hk : ∀ s∈pre++r::post, charBit f s.tag=true → s.u∈ks ∧ s.v∈ks)
    (w : Cube ks.length) (pivot : Fin ks.length) (hw : w pivot=true)
    (hz : act (transpose (adjacency ks f (pre++r::post))) w = fun _ => false)
    (miss : InverseLeaf.pairing y (applyForm (invForm f) x) = false) :
    w (index ks x hx) = true := by
  cases bit : w (index ks x hx) with
  | true => rfl
  | false =>
    have h := leaf33 len f hf _ (directions ks) w pivot (index ks x hx) (index ks y hy) hw hz
      ((factorization _ f ks hk).trans he)
      (physical_leaf_row ks f pre r post x y hx hy hne lit orientation alone) bit
    rw [direction_index, direction_index, miss] at h
    contradiction



/-- The raw selected edge list retains each product occurrence before cancellation. -/
def rawEdge (ks : List LinVec) (f : Fin 16) (r : Row) : Option (Fin ks.length × Fin ks.length) :=
  if h : charBit f r.tag = true ∧ r.u∈ks ∧ r.v∈ks then
    some (index ks r.u h.2.1, index ks r.v h.2.2)
  else none

def rawEdges (ks : List LinVec) (f : Fin 16) (rs : List Row) :=
  rs.filterMap (rawEdge ks f)

omit [DecidableEq LinVec] in
private theorem parity_hit {α : Type} (xs : List α) (b : α → Bool)
    (h : parity xs b=true) : ∃ x ∈ xs, b x=true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases hx : b x with
    | true => exact ⟨x,List.Mem.head _,hx⟩
    | false =>
      obtain ⟨y,hy,hb⟩ := ih (by simpa [hx,false_bxor] using h)
      exact ⟨y,List.Mem.tail _ hy,hb⟩

private theorem edge_support (ks : List LinVec) (u v : LinVec) (hu : u∈ks) (hv : v∈ks)
    (i j : Fin ks.length) (hij : edge ks u v i j=true) :
    (index ks u hu = i ∧ index ks v hv = j) ∨ (index ks v hv = i ∧ index ks u hu = j) := by
  change bxor ((index ks u hu==i) && (index ks v hv==j))
    ((index ks v hv==i) && (index ks u hu==j)) = true at hij
  cases hab : ((index ks u hu==i) && (index ks v hv==j)) with
  | true => exact Or.inl (by simpa using hab)
  | false =>
    refine Or.inr ?_
    simpa only [hab,false_bxor,Bool.and_eq_true,beq_iff_eq] using hij

/-- Every surviving adjacency bit is backed by an actual selected physical product, in
one of the two orientations. Repeated products remain present in the returned edge list. -/
theorem raw_edge_support (ks : List LinVec) (f : Fin 16) (rs : List Row)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (i j : Fin ks.length) (h : adjacency ks f rs i j=true) :
    (i,j)∈rawEdges ks f rs ∨ (j,i)∈rawEdges ks f rs := by
  rw [adjacency_entry] at h
  obtain ⟨r,hr,hh⟩ := parity_hit _ _ h
  simp only [Bool.and_eq_true] at hh
  obtain ⟨lit,edge_hits⟩ := hh
  obtain ⟨hu,hv⟩ := cover r hr lit
  have e : (index ks r.u hu,index ks r.v hv)∈rawEdges ks f rs := by
    apply List.mem_filterMap.mpr
    exact ⟨r,hr,by simp [rawEdge,lit,hu,hv]⟩
  rcases edge_support ks r.u r.v hu hv i j edge_hits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl e
  · exact Or.inr e

/-- In physical coordinates the recovered witness includes its tag and its operand vectors. -/
theorem selected_product_witness (ks : List LinVec) (f : Fin 16) (rs : List Row)
    (i j : Fin ks.length) (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (h : adjacency ks f rs i j=true) : ∃ r∈rs, charBit f r.tag=true ∧
      ((r.u=ks.get i ∧ r.v=ks.get j) ∨ (r.u=ks.get j ∧ r.v=ks.get i)) := by
  rw [adjacency_entry] at h
  obtain ⟨r,hr,hh⟩ := parity_hit _ _ h
  simp only [Bool.and_eq_true] at hh
  obtain ⟨lit,edge_hits⟩ := hh
  obtain ⟨hu,hv⟩ := cover r hr lit
  have eu : ks.get (index ks r.u hu) = r.u := List.getElem_idxOf _
  have ev : ks.get (index ks r.v hv) = r.v := List.getElem_idxOf _
  refine ⟨r,hr,lit,?_⟩
  rcases edge_support ks r.u r.v hu hv i j edge_hits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨eu.symm,ev.symm⟩
  · exact Or.inr ⟨eu.symm,ev.symm⟩

/-- Reading a coordinate at its first physical occurrence, or zero off the cover. -/
def readDirection (ks : List LinVec) (z : Cube ks.length) (x : LinVec) : Bool :=
  if h : x ∈ ks then z (index ks x h) else false

private theorem position_sum (ks : List LinVec) (z : Cube ks.length) (x : LinVec) :
    parity (finList ks.length) (fun j => position ks x j && z j) = readDirection ks z x := by
  by_cases hx : x ∈ ks
  · let a := index ks x hx
    have pos (j : Fin ks.length) : position ks x j = decide (a = j) := by
      simp only [position, index, a, Bool.beq_eq_decide_eq]
      congr 1
      exact propext ⟨fun eq => Fin.ext eq,congrArg Fin.val⟩
    simp only [pos,readDirection,dite_eq_left hx]
    simpa only [mem_finList, decide_true, Bool.true_and] using
      single_sum (finList ks.length) (fin_nodup _) a z
  · have pos (j : Fin ks.length) : position ks x j = false := by
      have hn : ks.idxOf x ≠ j.val := by
        intro eq
        exact hx (List.idxOf_lt_length_iff.mp (eq.symm ▸ j.isLt))
      simp [position,hn]
    simp [readDirection,hx,pos]

/-- A kernel test on the physical list. For each row of the product, a slot
charges its opposite endpoint exactly when selected. The slot parity handles
parallel pairs and zero tags before any connected-component argument. -/
theorem act_on_slots (ks : List LinVec) (f : Fin 16) (rs : List Row) (z : Cube ks.length)
    (i : Fin ks.length) :
    act (adjacency ks f rs) z i = parity rs (fun r => charBit f r.tag &&
      bxor (position ks r.u i && readDirection ks z r.v)
        (position ks r.v i && readDirection ks z r.u)) := by
  unfold act
  simp only [adjacency_entry, ← parity_and]
  rw [parity_swap]
  apply parity_congr
  intro r _
  cases hf : charBit f r.tag
  · simp
  · simp only [Bool.true_and,edge,plus,outer,bxor_and_distrib_right,parity_xor]
    have factor (a b : LinVec) :
        parity (finList ks.length) (fun j => position ks a i && position ks b j && z j) =
          (position ks a i && readDirection ks z b) := by
      rw [Bool.and_comm, ← position_sum, ← parity_and]
      apply parity_congr
      intro j _
      cases position ks a i <;> cases position ks b j <;> cases z j <;> rfl
    rw [factor, factor]

end Matmul4x4.Proofs.TaggedAdjacency
