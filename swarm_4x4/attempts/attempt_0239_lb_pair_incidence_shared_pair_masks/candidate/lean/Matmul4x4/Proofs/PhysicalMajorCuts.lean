import Matmul4x4.Proofs.MajorLeafFailureWeights
import Matmul4x4.Proofs.ContractedEndpointBudget
import Matmul4x4.Proofs.MajorLeafWeights
import Matmul4x4.Proofs.AnnihilatorLeafBudget

namespace Matmul4x4.Proofs.PhysicalMajorCuts
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf TaggedAdjacency
open AllLeafFailures AnnihilatorLeafBudget MajorLeafCatalogue MajorLeafTables MajorLeafWeights
open GlobalEndpointBudget
abbrev F := Fin 16
variable [DecidableEq LinVec]

theorem same_degree (rs : List Row) (x : LinVec) :
    ContractedEndpointBudget.degree rs x = AllLeafFailures.degree rs x := by
  have count (sel : Row → LinVec) (rows : List Row) :
      ((rows.map (fun r => (sel r,r.tag))).filter (fun o => o.1==x)).length =
      sumList (fun r => if sel r=x then 1 else 0) rows := by
    induction rows with
    | nil => rfl
    | cons r rs ih => by_cases h : sel r=x <;> simp [h,ih,Nat.add_comm]
  simp only [ContractedEndpointBudget.degree,GlobalEndpointBudget.tags,star,occurrences,
    List.length_map,List.filter_append,List.length_append,count,AllLeafFailures.degree,sumList_add]

omit [DecidableEq LinVec] in
private theorem dedup_eq {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup) :
    xs.eraseDups=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := List.nodup_cons.mp nd
    have keep : xs.filter (fun b => !(b==x))=xs := List.filter_eq_self.mpr (fun b hb => by
      have ne : b≠x := fun e => h.1 (e ▸ hb)
      simp [ne])
    rw [List.eraseDups_cons,keep,ih h.2]

theorem same_nonleaves (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    (nonleaves rs ks).length = ContractedEndpointBudget.N rs ks := by
  simp only [nonleaves,dedup_eq ks nd,ContractedEndpointBudget.N,same_degree]

omit [DecidableEq LinVec] in
private theorem term_le {V : Type} (w : V → Nat) (xs : List V) (x : V) (hx : x∈xs) :
    w x ≤ sumList w xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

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

def actualMajor (rs : List Row) (ks : List LinVec) :=
  ofPredicate (fun f : F => decide (0<f.val ∧ 34≤(active rs f ks).length))

theorem actual_zero (rs : List Row) (ks : List LinVec) : has (actualMajor rs ks) 0=false := by
  simp [actualMajor,has_ofPredicate]

omit [DecidableEq LinVec] in
private theorem bool_count (b : Bool) : b.toNat=b2n b := by cases b <;> rfl

theorem actual_size (rs : List Row) (ks : List LinVec) :
    size (actualMajor rs ks) = (AllLeafFailures.high rs ks).length := by
  rw [actualMajor,size_ofPredicate]
  simp only [high,show points=finList 16 by decide,bool_count,count_indicator]

omit [DecidableEq LinVec] in
private theorem outside_zero (H : List F) (t l : F) :
    outsideCount H t l=0 ↔ ∀ f : F, InversePairingCharacter.failed t l f=true → f∈H := by
  constructor
  · intro h f fail
    by_cases mem : f∈H
    · exact mem
    · have w := term_le (fun f => if f∈H then 0 else b2n (InversePairingCharacter.failed t l f))
        (finList 16) f (mem_finList f)
      change _ ≤ outsideCount H t l at w
      simp [mem,fail,h] at w
  · intro h
    change sumList _ _ = 0
    have zero (f : F) : (if f∈H then 0 else b2n (InversePairingCharacter.failed t l f))=0 := by
      cases hm : InversePairingCharacter.failed t l f with
      | false => simp
      | true => simp [h f hm]
    simp only [zero,sumList_const,Nat.zero_mul]

theorem actual_eligible (rs : List Row) (ks : List LinVec) (t : F) :
    (MajorLeafCatalogue.tags (actualMajor rs ks)).testBit t.val=true ↔
      t∈compatibleTags (AllLeafFailures.high rs ks) := by
  rw [eligible_iff]
  simp only [actualMajor,has_ofPredicate,compatibleTags,List.mem_filter,mem_finList,true_and,
    decide_eq_true_eq,compatible_iff,outside_zero,AllLeafFailures.high]

def cutChars (q : Nat) := points.filter (fun f => q.testBit f.val)

omit [DecidableEq LinVec] in
theorem cut_size (q : Nat) : (cutChars q).length=pop q := by
  simp only [cutChars,pop_spec,bool_count,count_indicator]

omit [DecidableEq LinVec] in
theorem cut_hits (q : Nat) (t : F) :
    ((cutChars q).filter (fun f => charBit f t)).length=pop (q &&& seen t) := by
  simp only [cutChars,List.filter_filter,pop_spec,Nat.testBit_and,seen_spec,bool_count,count_indicator]
  congr 1
  apply List.filter_congr
  intro f _
  apply Bool.and_comm

private def oneTag : List F → Option F
  | [t] => some t
  | _ => none

private def twoTags : List F → Option (F×F)
  | [a,b] => some (a,b)
  | _ => none

def singles (rs : List Row) (ks : List LinVec) := ks.filterMap (fun x => oneTag (GlobalEndpointBudget.tags rs x))
def pairs (rs : List Row) (ks : List LinVec) := ks.filterMap (fun x => twoTags (GlobalEndpointBudget.tags rs x))

/-- Facts about a genuinely degree-one or degree-two cover; all three equalities are
about the same list of physical keys, which may include zero-tag stars. -/
theorem split_stars (rs : List Row) (ks : List LinVec) (f : F)
    (bounds : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x ∧ ContractedEndpointBudget.degree rs x≤2) :
    (singles rs ks).length + (pairs rs ks).length = ks.length ∧
    (pairs rs ks).length = ContractedEndpointBudget.N rs ks ∧
    sumList (fun x => b2n ((GlobalEndpointBudget.tags rs x).any (charBit f))) ks =
      sumList (leafAt f) (singles rs ks) + sumList (pairAt f) (pairs rs ks) := by
  induction ks with
  | nil => simp [singles,pairs,ContractedEndpointBudget.N]
  | cons x ks ih =>
    obtain ⟨a,b,c⟩ := ih (fun k hk => bounds k (List.Mem.tail _ hk))
    have low := bounds x (List.Mem.head _)
    change 0 < (GlobalEndpointBudget.tags rs x).length ∧ (GlobalEndpointBudget.tags rs x).length≤2 at low
    cases ts : GlobalEndpointBudget.tags rs x with
    | nil => simp [ts] at low
    | cons t tl =>
      cases tl with
      | nil =>
        simp only [singles,pairs, List.filterMap_cons,ts,oneTag,twoTags,List.length_cons,
          ContractedEndpointBudget.N,ContractedEndpointBudget.degree,List.filter_cons, sumList_cons,
          List.any_cons,List.any_nil,Bool.or_false] at a b c ⊢
        simp only [List.length_nil,Nat.reduceAdd, Nat.reduceLeDiff,decide_false, Bool.false_eq_true, ite_false]
        simp only [leafAt,bool_count] at *
        omega
      | cons u tl =>
        cases tl with
        | nil =>
          simp only [singles,pairs, List.filterMap_cons,ts,oneTag,twoTags,List.length_cons,
            ContractedEndpointBudget.N,ContractedEndpointBudget.degree,List.filter_cons, sumList_cons,
            List.any_cons,List.any_nil,Bool.or_false] at a b c ⊢
          simp only [List.length_nil,Nat.reduceAdd,Nat.reduceLeDiff,decide_true,ite_true,List.length_cons]
          simp only [pairAt,bool_count] at *
          omega
        | cons v vs => simp [ts] at low



omit [DecidableEq LinVec] in
private theorem single_shape (ts : List F) (t : F) (h : oneTag ts=some t) : ts=[t] := by
  cases ts with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => change some x=some t at h; rw [Option.some.inj h]
    | cons => contradiction

theorem singleton_eligible (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (noNear : (AllLeafFailures.near rs ks).length=0) (t : F) (ht : t∈singles rs ks) :
    t=0 ∨ t∈compatibleTags (AllLeafFailures.high rs ks) := by
  by_cases hz : t=0
  · exact Or.inl hz
  right
  have pt : 0<t.val := Nat.pos_of_ne_zero (fun e => hz (Fin.ext e))
  obtain ⟨x,hx,one⟩ := List.mem_filterMap.mp ht
  have star := single_shape _ _ one
  have deg : AllLeafFailures.degree rs x=1 := by
    rw [←same_degree]
    change (GlobalEndpointBudget.tags rs x).length=1
    rw [star]; rfl
  have mem : t∈GlobalEndpointBudget.tags rs x := star ▸ List.Mem.head _
  obtain ⟨r,hr,tag,side⟩ := tags_mem rs x t mem
  have raw := (operational_leaf rs ks x).mpr ⟨hx,deg,r,hr,tag ▸ pt,side⟩
  have lt := (label_of_incident rs ks x raw r hr side).trans tag
  have inadmissible := incompatible_leaf_count rs ks he hk
  rw [List.length_eq_zero_iff.mp noNear, sumList_nil] at inadmissible
  have clear := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero inadmissible)
  by_cases good : t∈compatibleTags (AllLeafFailures.high rs ks)
  · exact good
  · have xin : x∈(leaves rs ks).filter (fun x => decide ((label rs x).tag∉compatibleTags (AllLeafFailures.high rs ks))) :=
      List.mem_filter.mpr ⟨raw,decide_eq_true (lt ▸ good)⟩
    exact False.elim (List.not_mem_nil (clear ▸ xin))

theorem small_stars (rs : List Row) (ks : List LinVec)
    (hb : ContractedEndpointBudget.B rs ks=0)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x) :
    ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x ∧ ContractedEndpointBudget.degree rs x≤2 := by
  intro x hx
  have charge := term_le (fun k => ContractedEndpointBudget.degree rs k - 2) ks x hx
  change sumList (fun k => ContractedEndpointBudget.degree rs k-2) ks=0 at hb
  rw [hb] at charge
  exact ⟨used x hx,by omega⟩

/-- Physical degree-1 and degree-2 stars carry the weighted cut's actual rank demand.
Zero-tag singletons contribute zero. The bound counts every nonleaf once in N. -/
theorem weighted_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (hb : ContractedEndpointBudget.B rs ks=0) (hn : (AllLeafFailures.near rs ks).length=0)
    (q : Nat) (qh : pop q=10) (qpos : ∀ f : F, q.testBit f.val=true → 0<f.val)
    (leaf : ∀ t∈compatibleTags (AllLeafFailures.high rs ks), pop (q &&& seen t)≤4)
    (pair : ∀ t u : F, pop (q &&& (seen t ||| seen u))≤9) :
    320 ≤ 4*(ks.length-ContractedEndpointBudget.N rs ks)+9*ContractedEndpointBudget.N rs ks := by
  have sizes := small_stars rs ks hb used
  have parts := split_stars rs ks 0 sizes
  have wl (f : F) (hit : q.testBit f.val=true) :
      32≤sumList (leafAt f) (singles rs ks)+sumList (pairAt f) (pairs rs ks) := by
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f (qpos f hit)
    have rank := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
      rw [←he f]; exact selected_iota f rs _ (active_cover rs f ks hk) i)
    rw [←(split_stars rs ks f sizes).2.2, count_indicator]
    simpa only [active,active_filter ks _ nd,GlobalEndpointBudget.tags] using rank
  have caps (t : F) (ht : t∈singles rs ks) : pop (q &&& seen t)≤4 := by
    rcases singleton_eligible rs ks he hk hn t ht with h|h
    · subst t; simp [show seen 0=0 by decide,show pop 0=0 by decide]
    · exact leaf t h
  have price := weighted_count q (singles rs ks) (pairs rs ks) wl caps pair
  rw [qh] at price
  omega

/-- Transfer a finite orthogonal-bitmask result to the contracted nonleaf count and
the canonical near failures. The catalogue may choose any mask with the stated caps. -/
theorem two_from_mask (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (q : Nat) (size : pop q = 7)
    (dark : ∀ f : F, q.testBit f.val=true → 0<f.val ∧
      ∀ t : F, (MajorLeafCatalogue.tags (actualMajor rs ks)).testBit t.val=true → charBit f t=false)
    (hits : ∀ t : F, pop (q &&& seen t)≤4) :
    224 ≤ 7*ContractedEndpointBudget.N rs ks + 4*sumList (misses rs ks) (AllLeafFailures.near rs ks) := by
  have bits (f : F) (hf : f∈cutChars q) := (List.mem_filter.mp hf).2
  have charge := annihilator_budget rs ks (cutChars q) 4 he hk
    (fun f hf => (dark f (bits f hf)).1)
    (fun f hf t ht => (dark f (bits f hf)).2 t ((actual_eligible rs ks t).2 ht))
    (fun t _ _ => (cut_hits q t) ▸ hits t)
  simpa only [cut_size,size,same_nonleaves rs ks nd] using charge

theorem one_from_point (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (f : F) (hf : 0<f.val)
    (dark : ∀ t : F, (MajorLeafCatalogue.tags (actualMajor rs ks)).testBit t.val=true → charBit f t=false) :
    32 ≤ ContractedEndpointBudget.N rs ks + sumList (misses rs ks) (AllLeafFailures.near rs ks) := by
  have charge := annihilator_budget rs ks [f] 1 he hk
    (fun g h => (List.mem_singleton.mp h) ▸ hf)
    (fun g hg t ht => (List.mem_singleton.mp hg) ▸ dark t ((actual_eligible rs ks t).2 ht))
    (fun _ _ _ => List.length_filter_le ..)
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,same_nonleaves rs ks nd] using charge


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

/-- The cut-local failures of one endpoint. On the full-span cut every such
failure occurs at a near character with exactly 33 active endpoints. -/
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

/-- A ten-character cut disjoint from the major support charges excess leaf
visibility to the same near characters that supplied the rank demand. -/
theorem ten_cut_failure_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (q : Nat) (qsize : pop q=10)
    (qpos : ∀ f : F, q.testBit f.val=true → 0<f.val)
    (noMajor : ∀ f : F, q.testBit f.val=true → has (actualMajor rs ks) f=false)
    (leafCap : ∀ t l : F, pop (q &&& seen t) ≤ 4 + MajorLeafFailureWeights.cutFailures q t l)
    (pairCap : ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) :
    let U := ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
    320 + U ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks +
      sumList (misses rs ks) ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))) := by
  classical
  let m := actualMajor rs ks
  let cs := cutChars q
  let star := GlobalEndpointBudget.tags rs
  let deg := ContractedEndpointBudget.degree rs
  let middle := fun x => b2n (decide (2≤deg x))
  let light := fun f x => b2n ((star x).any (charBit f))
  let near := fun f => decide ((active rs f ks).length=33)
  have qlen : cs.length=10 := (cut_size q).trans qsize
  have lower := sumList_le (fun f => 32+b2n (near f))
      (fun f => sumList (light f) ks) cs (by
    intro f hf
    have qf := (List.mem_filter.mp hf).2
    have pos := qpos f qf
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f pos
    have floor := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
      rw [←he f]; exact selected_iota f rs _ (active_cover rs f ks hk) i)
    have cnt : (active rs f ks).length = sumList (light f) ks := by
      rw [active,active_filter ks _ nd,count_indicator]
      rfl
    rw [←cnt]
    by_cases hit : (active rs f ks).length=33
    · simp [near,hit]
    · simpa [near,hit] using floor)
  rw [sumList_add,sumList_const,qlen,count_indicator,sum_swap_cut ks cs (fun x f => light f x)] at lower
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
  have summed := Nat.le_trans lower upper
  have swap : sumList (selectedFailures rs q) ks = sumList (misses rs ks) cs := by
    change sumList (fun x => sumList (fun f => b2n (fails rs f x)) cs) ks = _
    rw [←sum_swap_cut ks cs (fun x f => b2n (fails rs f x))]
    simp only [failure_count_on_cover rs ks nd]
  have partition := filter_partition_sumList (misses rs ks) near (fun f => !near f) cs
    (fun _ _ => rfl)
  have blank : sumList (misses rs ks) (cs.filter (fun f => !near f)) = 0 := by
    have bound := sumList_le (misses rs ks) (fun _ => 0) (cs.filter (fun f => !near f)) (by
      intro f hf
      obtain ⟨hc,hn⟩ := List.mem_filter.mp hf
      have hfc := (List.mem_filter.mp hc).2
      have notMajor := noMajor f hfc
      have not33 : (active rs f ks).length≠33 := by simpa [near] using hn
      apply Nat.le_of_eq
      change ((leaves rs ks).filter (fails rs f)).length = 0
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      intro fail
      obtain ⟨pos,ge33⟩ := fail_excess rs ks f x he hk hx fail
      have ge34 : 34≤(active rs f ks).length := by omega
      have yes : has m f=true := by simp [m,actualMajor,has_ofPredicate,pos,ge34]
      simp only [m] at yes
      simp [yes] at notMajor)
    simpa [sumList_const] using Nat.eq_zero_of_le_zero
      (by simpa [sumList_const] using bound :
        sumList (misses rs ks) (cs.filter (fun f => !near f)) ≤ 0)
  rw [swap,partition,blank,Nat.add_zero] at summed
  exact summed


/-- Sum the physical near-character component capacities over the cut. -/
theorem ten_cut_near_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (q : Nat) (qsize : pop q=10)
    (qpos : ∀ f : F, q.testBit f.val=true → 0<f.val)
    (noMajor : ∀ f : F, q.testBit f.val=true → has (actualMajor rs ks) f=false)
    (leafCap : ∀ t l : F, pop (q &&& seen t) ≤ 4 + MajorLeafFailureWeights.cutFailures q t l)
    (pairCap : ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) :
    let U := ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
    320 ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks + (1+ContractedEndpointBudget.B rs ks)*U := by
  let nearCut := (cutChars q).filter (fun f => decide ((active rs f ks).length=33))
  let B := ContractedEndpointBudget.B rs ks
  have cut := ten_cut_failure_budget rs ks nd he hk used q qsize qpos noMajor leafCap pairCap
  change 320 + nearCut.length ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks + B +
    sumList (misses rs ks) nearCut at cut
  have cap := sumList_le (misses rs ks) (fun _ => 2+B) nearCut (by
    intro f hf
    obtain ⟨hc,hn⟩ := List.mem_filter.mp hf
    have pos := qpos f (List.mem_filter.mp hc).2
    have on : f ∈ AllLeafFailures.near rs ks :=
      List.mem_filter.mpr ⟨mem_finList f, decide_eq_true ⟨pos,of_decide_eq_true hn⟩⟩
    have missesBound := near_cap rs ks f he hk on
    dsimp only [capacity] at missesBound
    have branches := GlobalEndpointBudget.selected_total ks rs nd f
    dsimp only at branches
    rw [branches] at missesBound
    have branch := sumList_le (fun k => ((GlobalEndpointBudget.tags rs k).filter (charBit f)).length-2)
      (fun k => (GlobalEndpointBudget.tags rs k).length-2) ks
      (fun k _ => Nat.sub_le_sub_right (List.length_filter_le _ _) 2)
    change _ ≤ B at branch
    omega)
  rw [sumList_const,show 2+B=1+(1+B) by omega,Nat.add_mul,Nat.one_mul] at cap
  change 320 ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks + B + (1+B)*nearCut.length
  omega

theorem weighted_near_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (four : (AllLeafFailures.high rs ks).length=4)
    (span : ¬ MajorLeafCuts.Annihilator (actualMajor rs ks)) :
    let q := weighted (MajorLeafCatalogue.tags (actualMajor rs ks))
    let U := ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
    320 ≤ 4*ks.length + 5*ContractedEndpointBudget.N rs ks +
      ContractedEndpointBudget.B rs ks + (1+ContractedEndpointBudget.B rs ks)*U := by
  let m := actualMajor rs ks
  have size : MajorLeafCatalogue.size m=4 := (actual_size rs ks).trans four
  obtain ⟨noMajor,leafCap⟩ := MajorLeafFailureWeights.leaf_failure_charge m (actual_zero rs ks) size span
  obtain dead|⟨_,qsize,_,pairCap⟩ := MajorLeafCuts.four_cut m (actual_zero rs ks) size
  · exact (span dead).elim
  · exact ten_cut_near_budget rs ks nd he hk used _ qsize (weighted_nonzero _) noMajor leafCap pairCap

end Matmul4x4.Proofs.PhysicalMajorCuts
