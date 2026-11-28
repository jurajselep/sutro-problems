import Matmul4x4.Proofs.MajorLeafFailureWeights
import Matmul4x4.Proofs.PhysicalMajorCuts
import Matmul4x4.Proofs.TaggedAdjacency

namespace Matmul4x4.Proofs.RankMajorLeafCuts
abbrev F := Fin 16
open Pigeonhole Algebra CharacterRows CharacterIntersection
open MajorLeafTables MajorLeafCatalogue MajorLeafCuts MajorLeafWeights EndpointStarBudget InverseLeaf

/-- The leaf-failure and rank-major cuts are inconsistent at 36 products and
51 directions. The cut with ten characters credits cut-local nullity to the
lower bound on the number of visible directions. -/
theorem exclude_51_low (H B J Z F N : Nat)
    (endpoints : N+B=21)
    (spent : J+2*H+2*B+8*Z≤12)
    (failure : F≤(2+B)*J)
    (leaf : (30+B-Z)*(2-H)≤F)
    (two : H=2 → 224≤7*N+4*F)
    (three : H=3 → (224≤7*N+4*F) ∨ (480≤15*N+8*F) ∨
      (320≤204+5*N+B+(1+B)*J))
    (four : H=4 → (32≤N+F) ∨ (320≤204+5*N+B+(1+B)*J)) :
    5≤H := by
  apply Classical.byContradiction
  intro h
  have hs : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
  have bs : B=0 ∨ B=1 ∨ B=2 ∨ B=3 ∨ B=4 ∨ B=5 ∨ B=6 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at leaf failure <;> omega
  · rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at leaf failure <;> omega
  · have cut := two rfl
    rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at failure <;> omega
  · rcases three rfl with cut|cut|cut <;>
      rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at failure cut <;> omega
  · rcases four rfl with cut|cut <;>
      rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at failure cut <;> omega

/-- For 52 directions and a frequent direction the same cuts leave only
three profiles. They all have zero unused visibility after the frequency charge. -/
theorem low_52_profiles (H B J Z F N : Nat)
    (small : H≤4) (branch : 2≤B) (endpoints : N+B=20)
    (spent : J+2*H+2*B+8*Z≤15)
    (failure : F≤(2+B)*J)
    (leaf : (32+B-Z)*(2-H)≤F)
    (two : H=2 → 224≤7*N+4*F)
    (three : H=3 → (224≤7*N+4*F) ∨ (480≤15*N+8*F) ∨
      (320≤208+5*N+B+(1+B)*J))
    (four : H=4 → (32≤N+F) ∨ (320≤208+5*N+B+(1+B)*J)) :
    (H=1 ∧ B=2 ∧ J=9) ∨ (H=1 ∧ B=3 ∧ J=7) ∨ (H=2 ∧ B=2 ∧ J=7) := by
  have hs : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
  have bs : B=2 ∨ B=3 ∨ B=4 ∨ B=5 ∨ B=6 ∨ B=7 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · rcases bs with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at leaf failure <;> omega
  · rcases bs with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at leaf failure <;> omega
  · have cut := two rfl
    rcases bs with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at failure <;> omega
  · rcases three rfl with cut|cut|cut <;>
      rcases bs with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at failure cut <;> omega
  · rcases four rfl with cut|cut <;>
      rcases bs with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at failure cut <;> omega

open AllLeafFailures PhysicalMajorCuts GlobalEndpointBudget TaggedAdjacency
open InversePairingCharacter AnnihilatorLeafBudget

variable [DecidableEq LinVec]

private theorem tags_mem (rs : List Row) (x : LinVec) (t : F) (h : t∈GlobalEndpointBudget.tags rs x) :
    ∃ r∈rs, r.tag=t ∧ (r.u=x ∨ r.v=x) := by
  obtain ⟨⟨v,s⟩,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨ho,eq⟩ := List.mem_filter.mp hs
  change (v==x)=true at eq
  have hx : v=x := eq_of_beq eq
  rcases List.mem_append.mp ho with hu|hv
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp hu
    exact ⟨r,hr,congrArg Prod.snd e,Or.inl ((congrArg Prod.fst e).trans hx)⟩
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp hv
    exact ⟨r,hr,congrArg Prod.snd e,Or.inr ((congrArg Prod.fst e).trans hx)⟩

omit [DecidableEq LinVec] in
private theorem bool_count (b : Bool) : b.toNat=b2n b := by cases b <;> rfl

omit [DecidableEq LinVec] in
private theorem sum_swap_cut {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    sumList (fun y => sumList (fun x => w x y) xs) ys =
      sumList (fun x => sumList (w x) ys) xs := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons,sumList_add,ih]

omit [DecidableEq LinVec] in
private theorem pair_cut_hits (q : Nat) (t u : F) :
    ((cutChars q).filter (fun f => charBit f t || charBit f u)).length =
      pop (q &&& (seen t ||| seen u)) := by
  simp only [cutChars,List.filter_filter,pop_spec,Nat.testBit_and,Nat.testBit_or,seen_spec,
    bool_count,count_indicator]
  congr 1
  apply List.filter_congr
  intro f _
  apply Bool.and_comm

/-- The cut-local failures of one endpoint. -/
private noncomputable def selectedFailures (rs : List Row) (q : Nat) (x : LinVec) : Nat :=
  sumList (fun f => b2n (fails rs f x)) (cutChars q)

omit [DecidableEq LinVec] in
private theorem selectedFailures_eq (rs : List Row) (q : Nat) (x : LinVec) :
    selectedFailures rs q x = MajorLeafFailureWeights.cutFailures q (label rs x).tag
      (InversePairingCharacter.functional x (label rs x).partner) := by
  have id (xs : List F) :
      sumList (fun f => b2n (fails rs f x)) (xs.filter (fun f => q.testBit f.val)) =
      sumList (fun f => (q.testBit f.val && fails rs f x).toNat) xs := by
    induction xs with
    | nil => rfl
    | cons f fs ih =>
      cases h : q.testBit f.val <;> simp [h,bool_count,ih]
  unfold selectedFailures cutChars MajorLeafFailureWeights.cutFailures
  rw [id]
  simp only [fails,InversePairingCharacter.failed,InversePairingCharacter.pairing_as_character]

private theorem failure_count_on_cover (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) (f : F) :
    sumList (fun x => b2n (fails rs f x)) ks = misses rs ks f := by
  classical
  rw [count_indicator]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ nd)
    (List.Pairwise.filter _ (leaves_nodup rs ks))).mpr
  intro x
  simp only [List.mem_filter,mem_leaves]
  constructor
  · rintro ⟨hx,fail⟩
    refine ⟨⟨hx,?_⟩,fail⟩
    apply Classical.byContradiction
    intro no
    have zero : ∀ f : F, charBit f 0=false := by decide
    simp [fails,label,dite_eq_right no,zero] at fail
  · rintro ⟨⟨hx,_⟩,fail⟩
    exact ⟨hx,fail⟩

/-- Work with the active nullity of rank-32 adjacencies on the cut. The
factorization and singular-component bound supply the two hypotheses
pointwise; the visibility argument uses the actual physical star list. -/
theorem ten_rank_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (q : Nat) (qsize : pop q=10) (nullity : F → Nat)
    (demand : ∀ f : F, q.testBit f.val=true → 32+nullity f≤(active rs f ks).length)
    (capacity : sumList (misses rs ks) (cutChars q) ≤
      (2+ContractedEndpointBudget.B rs ks)*sumList nullity (cutChars q))
    (leafCap : ∀ t l : F, pop (q &&& seen t) ≤ 4 + MajorLeafFailureWeights.cutFailures q t l)
    (pairCap : ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) :
    320 + sumList nullity (cutChars q) ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks +
      (2+ContractedEndpointBudget.B rs ks)*sumList nullity (cutChars q) := by
  classical
  let cs := cutChars q
  let star := GlobalEndpointBudget.tags rs
  let deg := ContractedEndpointBudget.degree rs
  let middle := fun x => b2n (decide (2≤deg x))
  let light := fun f x => b2n ((star x).any (charBit f))
  have qlen : cs.length=10 := (cut_size q).trans qsize
  have lower := sumList_le (fun f => 32+nullity f)
      (fun f => sumList (light f) ks) cs (by
    intro f hf
    have cnt : (active rs f ks).length = sumList (light f) ks := by
      rw [active,active_filter ks _ nd,count_indicator]
      rfl
    rw [←cnt]
    exact demand f (List.mem_filter.mp hf).2)
  rw [sumList_add,sumList_const,qlen,sum_swap_cut ks cs (fun x f => light f x)] at lower
  have upper := sumList_le (fun x => sumList (fun f => light f x) cs)
      (fun x => 4 + 5*middle x + (deg x-2) + selectedFailures rs q x) ks (by
    intro x hx
    have pos : 0 < deg x := used x hx
    have hdeg : deg x = (star x).length := rfl
    have hits : sumList (fun f => light f x) cs = (cs.filter (fun f => (star x).any (charBit f))).length :=
      (count_indicator _ _)
    rw [hits]
    cases tags : star x with
    | nil => simp [hdeg,tags] at pos
    | cons t ts =>
      cases ts with
      | nil =>
        have eq : deg x=1 := by simp [hdeg,tags]
        have vis : (cs.filter (fun f => [t].any (charBit f))).length = pop (q &&& seen t) := by
          simpa using cut_hits q t
        rw [vis]
        by_cases zero : t=0
        · subst t
          simp [show seen 0=0 by decide,show pop 0=0 by decide]
        · have key : 0<t.val := Nat.pos_of_ne_zero (fun ez => zero (Fin.ext ez))
          have present : t ∈ star x := tags ▸ List.Mem.head _
          obtain ⟨r,hr,tag,side⟩ := tags_mem rs x t present
          have leaf := (operational_leaf rs ks x).mpr
            ⟨hx,(same_degree rs x).symm.trans eq,r,hr,tag ▸ key,side⟩
          have labelTag := (label_of_incident rs ks x leaf r hr side).trans tag
          have cap := leafCap t (InversePairingCharacter.functional x (label rs x).partner)
          rw [selectedFailures_eq,labelTag]
          simpa [middle,eq] using cap
      | cons u ts =>
        cases ts with
        | nil =>
          have eq : deg x=2 := by simp [hdeg,tags]
          have vis : (cs.filter (fun f => [t,u].any (charBit f))).length =
              pop (q &&& (seen t ||| seen u)) := by
            simpa using pair_cut_hits q t u
          rw [vis]
          have cap := pairCap t u
          change pop (q &&& (seen t ||| seen u)) ≤ 9 at cap
          simp [middle,eq,b2n]
          omega
        | cons v vs =>
          have large : 3≤deg x := by simp [hdeg,tags]
          have cap := List.length_filter_le (fun f => (t::u::v::vs).any (charBit f)) cs
          rw [qlen] at cap
          simp only [List.any_cons] at cap
          have d2 : 2≤deg x := by omega
          simp [middle,d2,b2n]
          omega)
  have mul (xs : List LinVec) : sumList (fun x => 5*middle x) xs = 5*sumList middle xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.mul_add]
  simp only [sumList_add,sumList_const,mul] at upper
  rw [show sumList middle ks = ContractedEndpointBudget.N rs ks from count_indicator _ _] at upper
  change _ ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
    ContractedEndpointBudget.B rs ks + sumList (selectedFailures rs q) ks at upper
  have swap : sumList (selectedFailures rs q) ks = sumList (misses rs ks) cs := by
    change sumList (fun x => sumList (fun f => b2n (fails rs f x)) cs) ks = _
    rw [←sum_swap_cut ks cs (fun x f => b2n (fails rs f x))]
    simp only [failure_count_on_cover rs ks nd]
  rw [swap] at upper
  exact Nat.le_trans lower (Nat.le_trans upper
    (Nat.add_le_add_left capacity _))


/-- Apply a disjoint weighted cut to a mask defined by rank. The failure
capacity is pointwise on its complement, and nullity on the cut is charged
once to the demand and twice to the leaf capacity before branch excess. -/
theorem rank_mask_ten_cut (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (m : Major) (zero : has m 0=false)
    (caseCut : (size m=3 ∧ pop (orthogonal (MajorLeafCatalogue.tags m))=1) ∨
      (size m=4 ∧ ¬Annihilator m))
    (nullity : F → Nat) (J : Nat)
    (total : sumList nullity points ≤ J)
    (demand : ∀ f : F, 0<f.val → has m f=false → 32+nullity f≤(active rs f ks).length)
    (capacity : ∀ f : F, 0<f.val → has m f=false →
      misses rs ks f ≤ (2+ContractedEndpointBudget.B rs ks)*nullity f) :
    320 ≤ 4*ks.length+5*ContractedEndpointBudget.N rs ks+
      ContractedEndpointBudget.B rs ks+(1+ContractedEndpointBudget.B rs ks)*J := by
  have cut : ∃ q : Nat, pop q=10 ∧ (∀ f : F, q.testBit f.val=true → 0<f.val) ∧
      (∀ f : F, q.testBit f.val=true → has m f=false) ∧
      (∀ t l : F, pop (q &&& seen t) ≤ 4+MajorLeafFailureWeights.cutFailures q t l) ∧
      (∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) := by
    rcases caseCut with ⟨three,one⟩|⟨four,span⟩
    · exact MajorLeafFailureWeights.three_singleton_cut m zero three one
    · rcases four_cut m zero four with h|⟨_,n,_,pair⟩
      · exact (span h).elim
      · obtain ⟨disjoint,leaf⟩ := MajorLeafFailureWeights.leaf_failure_charge m zero four span
        exact ⟨_,n,weighted_nonzero _,disjoint,leaf,pair⟩
  obtain ⟨q,n,pos,disjoint,leaf,pair⟩ := cut
  let B := ContractedEndpointBudget.B rs ks
  have scale (k : Nat) (cs : List F) :
      sumList (fun f => k*nullity f) cs = k*sumList nullity cs := by
    induction cs <;> simp [sumList,Nat.mul_add, *]
  have cap := sumList_le (misses rs ks) (fun f => (2+B)*nullity f) (cutChars q) (by
    intro f hf
    have bit := (List.mem_filter.mp hf).2
    exact capacity f (pos f bit) (disjoint f bit))
  rw [scale] at cap
  have base := ten_rank_budget rs ks nd used q n nullity
    (fun f h => demand f (pos f h) (disjoint f h)) cap leaf pair
  have filter_le (cs : List F) : sumList nullity (cs.filter (fun f => q.testBit f.val)) ≤
      sumList nullity cs := by
    induction cs with
    | nil => simp
    | cons f fs ih =>
      cases h : q.testBit f.val <;> simp [h] <;> omega
  have bound : (1+B)*sumList nullity (cutChars q) ≤ (1+B)*J :=
    Nat.mul_le_mul_left (1+B) (Nat.le_trans (filter_le points) total)
  change _ ≤ 4*ks.length+5*ContractedEndpointBudget.N rs ks+B+
    (2+B)*sumList nullity (cutChars q) at base
  rw [show 2+B=1+(1+B) by omega, Nat.add_mul, Nat.one_mul] at base
  change 320 ≤ 4*ks.length+5*ContractedEndpointBudget.N rs ks+B+(1+B)*J
  omega

omit [DecidableEq LinVec] in
/-- The frequency-one cut leaves a finite set of tight profiles. A single
independent frequent star lowers the component failure budget enough to
exclude all three. -/
theorem exclude_52_tight (H B J F : Nat)
    (profile : (H=1 ∧ B=2 ∧ J=9) ∨ (H=1 ∧ B=3 ∧ J=7) ∨ (H=2 ∧ B=2 ∧ J=7))
    (sharp : F≤(1+B)*J+1)
    (one : H=1 → 32+B≤F) (two : H=2 → 224≤7*(20-B)+4*F) : False := by
  rcases profile with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp at sharp one two <;> omega

section Image
open SharedImageLeaf
omit [DecidableEq LinVec] in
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

omit [DecidableEq LinVec] in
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

omit [DecidableEq LinVec] in
/-- Evaluating a unit row reads exactly its supported coordinate. -/
private theorem act_unit_row {n : Nat} (M : Matrix n n) (i j : Fin n) (z : Cube n)
    (row : ∀ k, M i k = (j == k)) : act M z i = z j := by
  unfold act
  calc
    _ = parity (finList n) (fun k => decide (j=k) && z k) := by
      apply parity_congr
      intro k _
      rw [row, Bool.beq_eq_decide_eq]
    _ = z j := by
      simpa [mem_finList] using single_sum (finList n) (fin_nodup _) j z

omit [DecidableEq LinVec] in
private theorem right_character [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (f : Fin 16) (hf : 0 < f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) (v : LinVec) :
    act (directions ks) (act (adjacency ks f rs)
      (act (transpose (directions ks)) (applyForm (invForm f) v))) = v := by
  rw [act_mul (adjacency ks f rs), act_mul (directions ks), factorization rs f ks, he]
  · change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v) = v
    rw [← form_eq]
    exact apply_inverse f hf v
  · exact fun r hr _ => cover r hr

omit [DecidableEq LinVec] in
/-- The image criterion for the physical leaf row works at any active support
size, as long as the adjacency image has a 32-bit code. -/
private theorem tagged_leaf_on_image [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (f : Fin 16) (hf : 0 < f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (hc : ∀ a b, code (act (adjacency ks f rs) a) = code (act (adjacency ks f rs) b) →
      act (adjacency ks f rs) a = act (adjacency ks f rs) b)
    (x y : LinVec) (hx : x ∈ ks) (hy : y ∈ ks)
    (row : ∀ k, adjacency ks f rs (index ks x hx) k = (index ks y hy == k))
    (lift : ∃ a, act (adjacency ks f rs) a = position ks x) :
    pairing y (applyForm (invForm f) x) = true := by
  obtain ⟨a, ha⟩ := lift
  have hi := image_identity (act (adjacency ks f rs)) (act (directions ks))
    (act (transpose (directions ks))) (applyForm (invForm f)) code hc
    (right_character rs ks f hf he cover) a
  rw [ha, recover_direction ks x hx] at hi
  have bit := congrFun hi (index ks x hx)
  rw [act_unit_row _ _ _ _ row, position_index] at bit
  change pairing (fun i => directions ks i (index ks y hy)) (applyForm (invForm f) x) =
    decide (x = x) at bit
  rw [direction_index] at bit
  simpa using bit


/-- Every failed physical leaf lies outside the rank-32 adjacency image,
even when the active coordinate count exceeds 33. The image hypothesis
is a 32-bit injective code, so it can be supplied by binary elimination. -/
theorem missed_leaf_outside_image (rs : List Row) (ks : List LinVec) (f : F)
    (hf : 0<f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (hc : ∀ a b, code (act (adjacency ks f rs) a) = code (act (adjacency ks f rs) b) →
      act (adjacency ks f rs) a = act (adjacency ks f rs) b)
    (x : LinVec) (hx : x∈leaves rs ks) (miss : fails rs f x = true) :
    ¬ ∃ a, act (adjacency ks f rs) a = position ks x := by
  intro lift
  obtain ⟨hx,l,hl⟩ := (mem_leaves rs ks x).mp hx
  rw [fails, label_eq rs x l hl, Bool.and_eq_true, Bool.not_eq_true'] at miss
  obtain ⟨_,hne,pre,r,post,hr,tag,ori,alone⟩ := hl
  have present : r∈rs := hr ▸ List.mem_append_right _ (List.Mem.head _)
  obtain ⟨hu,hv⟩ := cover r present
  have hy : l.partner ∈ ks := ori.elim (fun o => o.2 ▸ hv) (fun o => o.1 ▸ hu)
  have row := physical_leaf_row ks f pre r post x l.partner hx hy hne (tag ▸ miss.1)
    ori (fun s hs _ => alone s hs)
  rw [←hr] at row
  have hit := tagged_leaf_on_image rs ks f hf he cover code hc x l.partner hx hy row lift
  rw [miss.2] at hit
  contradiction

end Image
end Matmul4x4.Proofs.RankMajorLeafCuts
