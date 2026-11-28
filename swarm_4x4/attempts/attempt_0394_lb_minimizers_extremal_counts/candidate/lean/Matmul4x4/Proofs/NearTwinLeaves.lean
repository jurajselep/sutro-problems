import Matmul4x4.Proofs.PhysicalBranchTotals

namespace Matmul4x4.Proofs.NearTwinLeaves
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf
open SharedImageLeaf TaggedAdjacency PhysicalCharacterBudget GlobalEndpointBudget EndpointStarBudget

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

private theorem parity_single {V : Type} [DecidableEq V] (xs : List V)
    (nd : xs.Nodup) (x : V) (w : V → Bool) :
    parity xs (fun i => w i && decide (x=i)) = (w x && decide (x∈xs)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp nd).2]
    by_cases h : x=a
    · subst a
      simp [(List.nodup_cons.mp nd).1, bxor_false]
    · simp [h, false_bxor]

/-- Equal adjacency rows at distinct vertices give a two-coordinate left-null vector. -/
private theorem twin_null {n : Nat} (M : Matrix n n) (a b : Fin n)
    (same : ∀ j, M a j = M b j) :
    act (transpose M) (fun i => bxor (a==i) (b==i)) = (fun _ => false) := by
  funext j
  change parity (finList n) (fun i => M i j && bxor (a==i) (b==i)) = false
  simp only [and_bxor_distrib_left, parity_xor, Bool.beq_eq_decide_eq]
  have single (x : Fin n) :
      parity (finList n) (fun i => M i j && decide (x=i)) = M x j := by
    have nd : (finList n).Nodup := fin_nodup n
    simpa [mem_finList] using parity_single (finList n) nd x (fun i => M i j)
  rw [single, single, same j, bxor_self]

private theorem act_twins {n m : Nat} (M : Matrix n m) (a b : Fin m) (i : Fin n) :
    act M (fun k => bxor (a==k) (b==k)) i = bxor (M i a) (M i b) := by
  unfold act
  simp only [and_bxor_distrib_left, parity_xor, Bool.beq_eq_decide_eq]
  have single (x : Fin m) :
      parity (finList m) (fun j => M i j && decide (x=j)) = M i x := by
    simpa [mem_finList] using parity_single (finList m) (fin_nodup m) x (M i)
  rw [single, single]

private theorem act_unit_row {n : Nat} (M : Matrix n n) (i j : Fin n) (z : Cube n)
    (row : ∀ k, M i k = (j==k)) : act M z i = z j := by
  unfold act
  simp only [row, Bool.beq_eq_decide_eq, Bool.and_comm]
  simpa [mem_finList] using parity_single (finList n) (fin_nodup n) j z

/-- At support 33, distinct selected leaves with a common partner force
opposite inverse pairings at those leaves and a successful pairing at every
other leaf. The full character therefore needs at most one failed-leaf slot. -/
theorem matrix_budget (f : F) (hf : 0<f.val)
    (M : Matrix 33 33) (X : Matrix 32 33)
    (factor : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f))
    (a b j : Fin 33) (ne : a≠b)
    (row_a : ∀ k, M a k = (j==k)) (row_b : ∀ k, M b k = (j==k))
    (failed : List (Fin 33)) (nd : failed.Nodup)
    (miss : ∀ i∈failed, ∃ v, (∀ k, M i k = (v==k)) ∧
      pairing (fun k => X k v) (applyForm (invForm f) (fun k => X k i))=false) :
    failed.length ≤ 1 := by
  let w : Cube 33 := fun i => bxor (a==i) (b==i)
  have hw : w a=true := by simp [w, Bool.beq_eq_decide_eq, Ne.symm ne, bxor]
  have hb : w b=true := by simp [w, Bool.beq_eq_decide_eq, ne, bxor]
  have hz : act (transpose M) w = (fun _ => false) :=
    twin_null M a b (fun k => (row_a k).trans (row_b k).symm)
  let inv := applyForm (invForm f)
  let S := fun y => act M (act (transpose X) (inv y))
  have right (v) : act X (S v)=v := by
    change act X (act M (act (transpose X) (inv v)))=v
    rw [act_mul M (transpose X), act_mul X, factor]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v)=v
    rw [←form_eq]
    exact apply_inverse f hf v
  have orth (v) : dot w (S v)=false := by
    change dot w (act M (act (transpose X) (inv v)))=false
    rw [dot_act, hz]
    simp [dot]
  have self : dot w w=false := by
    change act (fun _ : Fin 1 => w) w 0=false
    rw [show act (fun _ : Fin 1 => w) w 0 = bxor (w a) (w b) from act_twins _ a b 0, hw, hb]
    rfl
  obtain ⟨v,hv⟩ := section_covers w a hw S (act X) right orth w self
  have v_eq : v=act X w := (right v).symm.trans (congrArg (act X) hv)
  have one : act (transpose X) (inv (act X w)) j=true := by
    have e := congrFun hv a
    change act M (act (transpose X) (inv v)) a=w a at e
    rwa [act_unit_row M a j _ row_a, v_eq, hw] at e
  let pa := pairing (fun k => X k j) (inv (fun k => X k a))
  let pb := pairing (fun k => X k j) (inv (fun k => X k b))
  have opp : bxor pa pb=true := by
    have eX : act X w = fun i => bxor (X i a) (X i b) := funext (act_twins X a b)
    rw [eX] at one
    change pairing (fun i => X i j) (inv (fun i => bxor (X i a) (X i b)))=true at one
    simpa only [pa,pb,inv,applyForm,pairing,and_bxor_distrib_left,parity_xor] using one
  let bad := if pa then b else a
  have sub : failed ⊆ [bad] := by
    intro i hi
    obtain ⟨v,row,fail⟩ := miss i hi
    have partner (l) (hl : ∀ k, M l k = (j==k)) (eq : i=l) : v=j := by
      have eqrow := (row v).symm.trans (eq ▸ hl v)
      simpa [Bool.beq_eq_decide_eq, eq_comm] using eqrow
    by_cases ea : i=a
    · have hpa : pa=false := by simpa [pa,inv,ea,partner a row_a ea] using fail
      simp [bad,hpa,ea]
    by_cases eb : i=b
    · have hpb : pb=false := by simpa [pb,inv,eb,partner b row_b eb] using fail
      have hpa : pa=true := by simpa [hpb,bxor_false] using opp
      simp [bad,hpa,eb]
    have good := leaf_of_character f hf M X w a i v hw hz factor row
      (by simp [w,Bool.beq_eq_decide_eq,Ne.symm ea,Ne.symm eb,bxor])
    rw [fail] at good
    contradiction
  exact nd.length_le_of_subset sub

/-- A second pair of identical rows must occupy the same two coordinates.
This bounds the number of selected twin pairs in one near character by one,
even when different physical centers could host the pairs. -/
theorem twin_pair_unique (f : F) (hf : 0<f.val)
    (M : Matrix 33 33) (X : Matrix 32 33)
    (factor : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f))
    (a b c d : Fin 33) (ab : a≠b) (cd : c≠d)
    (row_ab : ∀ k, M a k=M b k) (row_cd : ∀ k, M c k=M d k) :
    ∀ i, (i=a ∨ i=b) ↔ (i=c ∨ i=d) := by
  let w : Cube 33 := fun i => bxor (a==i) (b==i)
  let z : Cube 33 := fun i => bxor (c==i) (d==i)
  have hw : w a=true := by simp [w,Bool.beq_eq_decide_eq,Ne.symm ab,bxor]
  have hz : z c=true := by simp [z,Bool.beq_eq_decide_eq,Ne.symm cd,bxor]
  have right (v) : act X (act M (act (transpose X) (applyForm (invForm f) v)))=v := by
    rw [act_mul M (transpose X), act_mul X, factor]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v)=v
    rw [←form_eq]
    exact apply_inverse f hf v
  have eq := NullConfinement.null_unique M X (invForm f) w a hw
    (twin_null M a b row_ab) right z (twin_null M c d row_cd)
  have za : z a=true := by
    have e := eq c
    rw [hz] at e
    exact (Bool.and_eq_true_iff.mp e.symm).2
  intro i
  have val := eq i
  rw [za,Bool.and_true] at val
  have support (x y : Fin 33) (ne : x≠y) :
      bxor (x==i) (y==i)=true ↔ i=x ∨ i=y := by
    by_cases ex : i=x
    · subst x
      simp [Bool.beq_eq_decide_eq, Ne.symm ne,bxor]
    · by_cases ey : i=y
      · subst y
        simp [Bool.beq_eq_decide_eq, Ne.symm ex,bxor]
      · simp [Bool.beq_eq_decide_eq, Ne.symm ex,Ne.symm ey,ex,ey,bxor]
  exact (support a b ab).symm.trans ((iff_of_eq (congrArg (· = true) val.symm)).trans (support c d cd))

private theorem matrix_at_length {n : Nat} (len : n=33) (f : F) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n)
    (factor : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f))
    (a b j : Fin n) (ne : a≠b)
    (row_a : ∀ k, M a k = (j==k)) (row_b : ∀ k, M b k = (j==k))
    (failed : List (Fin n)) (nd : failed.Nodup)
    (miss : ∀ i∈failed, ∃ v, (∀ k, M i k = (v==k)) ∧
      pairing (fun k => X k v) (applyForm (invForm f) (fun k => X k i))=false) :
    failed.length ≤ 1 := by
  subst n
  exact matrix_budget f hf M X factor a b j ne row_a row_b failed nd miss

private theorem selection_injective (ts : List F)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true) (a b : F)
    (h : ts.map (charBit a) = ts.map (charBit b)) : a=b := by
  apply Classical.byContradiction
  intro ne
  have table : (finList 16).all (fun x => (finList 16).all (fun y =>
      decide ((LocalBranch.plus x y).val=0 ↔ x=y) &&
      (finList 16).all (fun t =>
        decide (charBit (LocalBranch.plus x y) t = bxor (charBit x t) (charBit y t))))) = true := by
    set_option maxRecDepth 16384 in
    set_option maxHeartbeats 3000000 in decide
  have hxy := forall_fin_of_all _ (forall_fin_of_all _ table a) b
  obtain ⟨hz,hxor⟩ := Bool.and_eq_true_iff.mp hxy
  have pos : 0<(LocalBranch.plus a b).val :=
    Nat.pos_of_ne_zero (fun e => ne ((of_decide_eq_true hz).mp e))
  obtain ⟨t,ht,visible⟩ := List.any_eq_true.mp (rank _ pos)
  have tag := of_decide_eq_true (forall_fin_of_all _ hxor t)
  rw [tag, List.map_inj_left.mp h t ht, bxor_self] at visible
  contradiction

private theorem word_branch (ts : List F) (f : F) :
    ((ts.map (charBit f)).filter id).length = (ts.filter (charBit f)).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ht : charBit f t <;> simp [ht, ih]

private theorem permitted_word (a b c d : Bool) (avoid : ¬(a=true ∧ b=true))
    (branch : 3 ≤ ([a,b,c,d].filter id).length) :
    [a,b,c,d] ∈ [[true,false,true,true],[false,true,true,true]] := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Two incident leaf slots at a full-rank four-star remove the full selector
and the two triples selecting both leaves. Only two positive words survive. -/
theorem two_leaf_star (l₁ l₂ t₁ t₂ : F) (fs : List F) (nd : fs.Nodup)
    (rank : ∀ f : F, 0<f.val → [l₁,l₂,t₁,t₂].any (charBit f)=true)
    (avoid : ∀ f∈fs, ¬(charBit f l₁=true ∧ charBit f l₂=true)) :
    sumList (fun f => ([l₁,l₂,t₁,t₂].filter (charBit f)).length-2) fs ≤ 2 := by
  let ts := [l₁,l₂,t₁,t₂]
  let words := fun f : F => ts.map (charBit f)
  let hit := fun f : F => decide (3 ≤ (ts.filter (charBit f)).length)
  have nd_map : ((fs.filter hit).map words).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.filter_sublist.nodup nd).imp (fun ne same => ne (selection_injective ts rank _ _ same))
  have small := nd_map.length_le_of_subset
    (l₂ := [[true,false,true,true],[false,true,true,true]]) (by
      intro w hw
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
      obtain ⟨mem,yes⟩ := List.mem_filter.mp hf
      apply permitted_word _ _ _ _ (avoid f mem)
      change 3 ≤ ((ts.map (charBit f)).filter id).length
      exact (word_branch ts f).symm ▸ of_decide_eq_true yes)
  have bound := sumList_le (fun f => (ts.filter (charBit f)).length-2) (fun f => b2n (hit f)) fs (by
    intro f hf
    have av := avoid f hf
    change ([l₁,l₂,t₁,t₂].filter (charBit f)).length-2 ≤
      b2n (decide (3 ≤ ([l₁,l₂,t₁,t₂].filter (charBit f)).length))
    cases ha : charBit f l₁ <;> cases hb : charBit f l₂ <;>
      cases hc : charBit f t₁ <;> cases hd : charBit f t₂ <;> simp_all)
  rw [count_indicator] at bound
  simp only [List.length_map,List.length_cons,List.length_nil] at small
  exact Nat.le_trans bound small

variable [DecidableEq LinVec]

/-- The parity graph of the selected physical products has two unit rows
with the same neighbor. This includes any two raw leaves with that neighbor. -/
def HasTwinLeaves (ks : List LinVec) (rs : List Row) (f : F) : Prop :=
  ∃ a b j : Fin ks.length, a≠b ∧
    (∀ k, adjacency ks f rs a k = (j==k)) ∧
    (∀ k, adjacency ks f rs b k = (j==k))

/-- One raw occurrence is selected at x, and its partner is y. -/
def SelectedLeafAt (rs : List Row) (f : F) (x y : LinVec) : Prop :=
  ∃ (pre : List Row) (r : Row) (post : List Row),
    rs = pre++r::post ∧ x≠y ∧ charBit f r.tag=true ∧
      ((r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x)) ∧
      (∀ s∈pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x)

private theorem selected_leaf_unit (ks : List LinVec) (rs : List Row) (f : F) (x y : LinVec)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (leaf : SelectedLeafAt rs f x y) :
    ∃ (hx : x∈ks) (hy : y∈ks), ∀ k,
      adjacency ks f rs (index ks x hx) k = (index ks y hy == k) := by
  obtain ⟨pre,r,post,rfl,ne,lit,ori,alone⟩ := leaf
  obtain ⟨hu,hv⟩ := cover r (List.mem_append_right _ (List.Mem.head _)) lit
  have mem : x∈ks ∧ y∈ks := by
    rcases ori with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv⟩
    · exact ⟨hv,hu⟩
  exact ⟨mem.1,mem.2,physical_leaf_row ks f pre r post x y mem.1 mem.2 ne lit ori alone⟩

/-- This certificate can be read straight from the raw selected operand
occurrences. It is unaffected by cancellation elsewhere in the graph. -/
theorem twins_of_selected (ks : List LinVec) (rs : List Row) (f : F) (x y root : LinVec)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (ne : x≠y) (left : SelectedLeafAt rs f x root) (right : SelectedLeafAt rs f y root) :
    HasTwinLeaves ks rs f := by
  obtain ⟨hx,hr,have_x⟩ := selected_leaf_unit ks rs f x root cover left
  obtain ⟨hy,_,have_y⟩ := selected_leaf_unit ks rs f y root cover right
  refine ⟨index ks x hx, index ks y hy, index ks root hr, ?_, have_x, have_y⟩
  intro e
  apply ne
  rw [← direction_index ks x hx, ← direction_index ks y hy, e]

theorem physical_budget_of_twins (ks : List LinVec) (len : ks.length=33) (f : F)
    (hf : 0<f.val) (rs : List Row)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (twins : HasTwinLeaves ks rs f) (failed : List (Fin ks.length)) (nd : failed.Nodup)
    (miss : ∀ i∈failed, MissedLeaf ks f rs i) : failed.length ≤ 1 := by
  obtain ⟨a,b,j,ne,ha,hb⟩ := twins
  apply matrix_at_length len f hf (adjacency ks f rs) (directions ks)
    ((factorization rs f ks cover).trans he) a b j ne ha hb failed nd
  intro i hi
  obtain ⟨pre,r,post,x,y,hx,rfl,rfl,hne,lit,ori,alone,hm⟩ := miss i hi
  obtain ⟨hu,hv⟩ := cover r (List.mem_append_right _ (List.Mem.head _)) lit
  have hy : y∈ks := by rcases ori with ⟨_,e⟩ | ⟨e,_⟩; exact e ▸ hv; exact e ▸ hu
  refine ⟨index ks y hy,physical_leaf_row _ _ _ _ _ _ _ hx hy hne lit ori alone,?_⟩
  rw [direction_index,direction_index,hm]

/-- The near characters eligible for branch charges after removing those
with a certified pair of unit rows at one neighbor. -/
def branchCharacters (ks : List LinVec) (rs : List Row) (marked : F → Bool) :=
  (near (fun f => (active rs f ks).length)).filter (fun f => !marked f)

/-- When an actual four-occurrence star has two distinguished neighbors
that are selected leaves whenever their tags are both selected, removing
the certified twin characters leaves at most two local branching units. -/
theorem physical_two_leaf_star (ks : List LinVec) (rs : List Row) (marked : F → Bool)
    (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (root x y : LinVec) (hroot : root∈ks) (ne : x≠y)
    (l₁ l₂ t₁ t₂ : F) (star : tags rs root=[l₁,l₂,t₁,t₂])
    (rank : ∀ f : F, 0<f.val → [l₁,l₂,t₁,t₂].any (charBit f)=true)
    (complete : ∀ f, HasTwinLeaves (active rs f ks) rs f → marked f=true)
    (leaves : ∀ f, charBit f l₁=true → charBit f l₂=true →
      SelectedLeafAt rs f x root ∧ SelectedLeafAt rs f y root) :
    sumList (fun f => selectedDegree ks f rs (index ks root hroot)-2)
      (branchCharacters ks rs marked) ≤ 2 := by
  simp only [selected_star,star]
  apply two_leaf_star _ _ _ _
  · exact List.filter_sublist.nodup (List.filter_sublist.nodup (by decide))
  · exact rank
  · intro f hf ⟨h₁,h₂⟩
    have absent := (List.mem_filter.mp hf).2
    have twins := twins_of_selected (active rs f ks) rs f x y root
      (active_cover rs f ks cover) ne (leaves f h₁ h₂).1 (leaves f h₁ h₂).2
    simp [complete f twins] at absent

def starCapacity (ts fs : List F) : Nat :=
  if ts.length=4 ∧ 15 ≤ weight ts then min (2*fs.length) (fs.length + b2n (fs.any (fun f => (ts.filter (charBit f)).length == 4)))
  else (ts.length-2)*fs.length

omit [DecidableEq LinVec] in
theorem star_sum (ts fs : List F) (nd : fs.Nodup) :
    sumList (fun f => (ts.filter (charBit f)).length-2) fs ≤ starCapacity ts fs := by
  have bound := sumList_le (fun f => (ts.filter (charBit f)).length-2)
    (fun _ => ts.length-2) fs
    (fun f _ => Nat.sub_le_sub_right (List.length_filter_le (charBit f) ts) 2)
  rw [sumList_const] at bound
  unfold starCapacity
  split
  · rename_i full
    apply Nat.le_min.mpr
    constructor
    · simpa [full.1] using bound
    · let sel := fun f => (ts.filter (charBit f)).length == 4
      change _ ≤ fs.length + b2n (fs.any sel)
      cases hs : fs.any sel with
      | true => simpa [hs,b2n] using LocalBranch.four_sum ts fs full.1 nd (all_visible ts full.2)
      | false =>
        have h := sumList_le (fun f => (ts.filter (charBit f)).length-2) (fun _ => 1) fs (by
          intro f hf
          have low := (List.any_eq_false.mp hs) f hf
          have ne : (ts.filter (charBit f)).length ≠ 4 := by simpa [sel] using low
          have cap : (ts.filter (charBit f)).length ≤ 4 := full.1 ▸ List.length_filter_le _ _
          omega)
        simpa [hs,b2n,sumList_const] using h
  · exact bound

omit [DecidableEq LinVec] in
private theorem sum_partition {V : Type} (xs : List V) (p : V → Bool) (g h : V → Nat) :
    sumList (fun v => if p v then g v else h v) xs =
      sumList g (xs.filter p) + sumList h (xs.filter (fun v => !p v)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : p a <;> simp [sumList_cons,ha,ih] <;> omega

private theorem near_positive (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (f : F)
    (len : (active rs f ks).length=33) : 0<f.val := by
  by_cases z : f=0
  · subst f
    have clear : active rs 0 ks = [] := by
      rw [active,active_filter ks _ nd]
      apply List.filter_eq_nil_iff.mpr
      intro k _
      have off : ∀ t : F, charBit 0 t = false := by decide
      simp [off]
    rw [clear] at len
    contradiction
  · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))

/-- Remove every certified twin-leaf character from the common branching
list and charge it just one failed leaf. At a full-rank degree-four vertex
the remaining U characters contribute at most min(2U,U+1). The extra unit
is needed only if an all-four selector remains eligible. -/
theorem physical_budget (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (marked : F → Bool) (cert : ∀ f, marked f=true → HasTwinLeaves (active rs f ks) rs f)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let fs := near (fun f => (active rs f ks).length)
    let bs := branchCharacters ks rs marked
    sumList (fun f => (failed f).length) fs ≤
      (fs.filter marked).length + 2*bs.length + sumList (fun k => starCapacity (tags rs k) bs) ks := by
  let fs := near (fun f => (active rs f ks).length)
  let bs := branchCharacters ks rs marked
  let branch := fun f => sumList (fun k => ((tags rs k).filter (charBit f)).length-2) ks
  have counted := sumList_le (fun f => (failed f).length)
    (fun f => if marked f then 1 else 2+branch f) fs (by
    intro f hf
    have len : (active rs f ks).length=33 := of_decide_eq_true (List.mem_filter.mp hf).2
    have pos := near_positive ks rs nd f len
    split
    · rename_i on
      exact physical_budget_of_twins _ len f pos rs (he f) (active_cover rs f ks cover)
        (cert f on) _ (ndf f) (miss f)
    · simpa only [branch,selected_total ks rs nd] using
        PhysicalCharacterBudget.physical_budget _ len f pos rs (he f)
          (active_cover rs f ks cover) _ (ndf f) (miss f))
  rw [sum_partition] at counted
  change _ ≤ sumList (fun _ => 1) (fs.filter marked) + sumList (fun f => 2+branch f) bs at counted
  rw [sumList_add,sumList_const,sumList_const,Nat.one_mul,←Nat.add_assoc] at counted
  change _ ≤ (fs.filter marked).length + 2*bs.length +
    sumList (fun f => sumList (fun k => ((tags rs k).filter (charBit f)).length-2) ks) bs at counted
  rw [swap bs ks] at counted
  have nd_bs : bs.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (by decide))
  exact Nat.le_trans counted (Nat.add_le_add_left (sumList_le _ _ _ (fun k _ =>
    star_sum (tags rs k) bs nd_bs)) _)

/-- The refinement uses one tagging of the actual products of every valid
program. Both the branch charges and the certificate use this same tagging. -/
theorem program_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
    ∀ (ks : List LinVec), ks.Nodup → (∀ r∈rs,r.u∈ks ∧ r.v∈ks) →
    ∀ marked : F → Bool, (∀ f, marked f=true → HasTwinLeaves (active rs f ks) rs f) →
    ∀ failed : (f : F) → List (Fin (active rs f ks).length),
      (∀ f, (failed f).Nodup) → (∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) →
      let fs := near (fun f => (active rs f ks).length)
      let bs := branchCharacters ks rs marked
      sumList (fun f => (failed f).length) fs ≤
        (fs.filter marked).length + 2*bs.length + sumList (fun k => starCapacity (tags rs k) bs) ks := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks nd cover marked cert failed ndf miss =>
    physical_budget ks rs nd he cover marked cert failed ndf miss⟩

end Matmul4x4.Proofs.NearTwinLeaves
