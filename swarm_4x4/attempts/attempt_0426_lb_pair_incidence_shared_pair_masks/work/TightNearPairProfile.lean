import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalMajorCuts

namespace Matmul4x4.Proofs.TightNearPair
set_option profiler true
set_option profiler.threshold 100
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency
open EndpointStarBudget GlobalEndpointBudget ContractedEndpointBudget
open MajorLeafTables (seen seen_spec pop)
open PhysicalMajorCuts (cutChars cut_size)

private theorem sum_congr {V : Type} (xs : List V) (p q : V → Nat)
    (h : ∀ x∈xs, p x=q x) : sumList p xs=sumList q xs :=
  Nat.le_antisymm (sumList_le _ _ _ (fun x hx => Nat.le_of_eq (h x hx)))
    (sumList_le _ _ _ (fun x hx => Nat.le_of_eq (h x hx).symm))

private theorem scale {V : Type} (xs : List V) (p : V → Nat) (a : Nat) :
    sumList (fun x => a*p x) xs=a*sumList p xs := by
  induction xs <;> simp [Nat.mul_add, *]

private theorem filter_sum {V : Type} (xs : List V) (p : V → Bool) (g : V → Nat) :
    sumList g (xs.filter p) = sumList (fun x => if p x then g x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

private theorem sum_even {V : Type} (xs : List V) (p : V → Nat)
    (h : ∀ x∈xs, p x % 2=0) : sumList p xs % 2=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumList_cons, Nat.add_mod, h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private def coord (j : Fin 4) : F := ⟨2^j.val, by
  have h : j.val ≤ 3 := by omega
  calc
    2^j.val ≤ 2^3 := Nat.pow_le_pow_right (by decide) h
    _ < 16 := by decide⟩

private def cut (t : F) := (finList 16).filter (fun f => charBit f t)
private def cutWeight (t : F) (ts : List F) :=
  sumList (fun f => b2n (ts.any (charBit f))) (cut t)

private theorem bit_zero : (finList 16).all (fun t => decide (charBit 0 t=false))=true := by decide

private theorem cut_count (t a b : F) :
    cutWeight t [a,b] = pop (seen t &&& (seen a ||| seen b)) := by
  rw [cutWeight, GlobalEndpointBudget.count_indicator, ←cut_size]
  simp only [cut,cutChars,MajorLeafCatalogue.points_eq_finList,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro f _
  simp [Nat.testBit_and,Nat.testBit_or,seen_spec,Bool.and_comm]

private theorem cut_even (j : Fin 4) (ts : List F)
    (d : ts.length=1 ∨ ts.length=2 ∨ (ts.length=4 ∧ weight ts=15)) :
    cutWeight (coord j) ts % 2=0 := by
  let t := coord j
  rcases d with h|h|⟨_,h⟩
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    have eq : cutWeight (coord j) [a] = cutWeight (coord j) [a,a] := by
      simp [cutWeight]
    rw [eq,cut_count]
    have tab : (finList 4).all (fun j => (finList 16).all (fun a =>
      decide (pop (seen (coord j) &&& (seen a ||| seen a)) % 2=0)))=true := by decide
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ tab j) a)
  · cases ts with
    | nil => simp at h
    | cons a ts =>
      have len : ts.length=1 := by simpa using h
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
      rw [cut_count]
      have tab : (finList 4).all (fun j => (finList 16).all (fun a => (finList 16).all (fun b =>
        decide (pop (seen (coord j) &&& (seen a ||| seen b)) % 2=0))))=true := by
        set_option maxRecDepth 16384 in
        set_option maxHeartbeats 6000000 in decide +kernel
      exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
        (forall_fin_of_all _ tab j) a) b)
  · have eq : cutWeight t ts=sumList (fun _ => 1) (cut t) := by
      apply sum_congr
      intro f hf
      have hf0 : f≠0 := by
        intro e
        have ht := (List.mem_filter.mp hf).2
        subst f
        rw [of_decide_eq_true (forall_fin_of_all _ bit_zero t)] at ht
        contradiction
      have hfpos : 0<f.val := Nat.pos_of_ne_zero (fun e => hf0 (Fin.ext e))
      simp [all_visible ts (Nat.le_of_eq h.symm) f hfpos,b2n]
    rw [eq,sumList_const,Nat.one_mul]
    have tab : (finList 16).all (fun t => decide ((cut t).length % 2=0))=true := by decide
    exact of_decide_eq_true (forall_fin_of_all _ tab t)

variable [DecidableEq LinVec]

private def size (rs : List Row) (ks : List LinVec) (f : F) := (active rs f ks).length

/-- Stars of degrees one, two, and full-rank four force an even number of
odd-support characters in each coordinate cut. -/
theorem near_even (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (support : ∀ f : F, 0<f.val → size rs ks f=32 ∨ size rs ks f=33 ∨ size rs ks f=34)
    (stars : ∀ k∈ks, degree rs k=1 ∨ degree rs k=2 ∨
      (degree rs k=4 ∧ weight (tags rs k)=15)) (j : Fin 4) :
    sumList (fun f => b2n (charBit f (coord j))) (AllLeafFailures.near rs ks) % 2=0 := by
  let t := coord j
  have sums : sumList (size rs ks) (cut t) =
      sumList (fun k => cutWeight t (tags rs k)) ks := by
    unfold cutWeight
    rw [←swap (cut t) ks]
    apply sum_congr
    intro f _
    change (active rs f ks).length = _
    rw [active,active_filter ks _ nd]
    exact (count_indicator _ _).symm
  have leftEven := sum_even ks (fun k => cutWeight t (tags rs k))
    (fun k hk => cut_even j _ (stars k hk))
  rw [←sums] at leftEven
  let mid := fun f => decide (0<f.val ∧ size rs ks f=33)
  let high := fun f => b2n (decide (size rs ks f=34))
  have eq : sumList (size rs ks) (cut t) =
      sumList (fun f => (32+b2n (mid f))+2*high f) (cut t) := by
    apply sum_congr
    intro f hf
    have pos : 0<f.val := by
      have h := (List.mem_filter.mp hf).2
      apply Classical.byContradiction
      intro no
      have e : f=0 := Fin.ext (by simp at no; omega)
      subst f
      rw [of_decide_eq_true (forall_fin_of_all _ bit_zero t)] at h
      contradiction
    rcases support f pos with h|h|h <;> simp [mid,high,h,pos,b2n]
  have comm :
      sumList (fun f => b2n (mid f)) (cut t) =
      sumList (fun f => b2n (charBit f t)) (AllLeafFailures.near rs ks) := by
    rw [cut,AllLeafFailures.near,filter_sum,filter_sum]
    apply sum_congr
    intro f _
    change (if charBit f t then b2n (mid f) else 0) =
      (if mid f then b2n (charBit f t) else 0)
    cases charBit f t <;> cases mid f <;> decide
  rw [eq,sumList_add,sumList_add,sumList_const,comm,scale] at leftEven
  change sumList (fun f => b2n (charBit f t)) (AllLeafFailures.near rs ks) % 2=0
  omega

private def isQuad (rs : List Row) (k : LinVec) := b2n (decide (4≤degree rs k))

private theorem quad_shape (rs : List Row) (ks : List LinVec) (used : ∀ k∈ks,0<degree rs k)
    (b : B rs ks=4) (c : 2≤C rs ks) :
    C rs ks=2 ∧ ∀ k∈ks, degree rs k=1 ∨ degree rs k=2 ∨ degree rs k=4 := by
  have lc : sumList (isQuad rs) ks=C rs ks := count_indicator _ _
  let excess := fun k => degree rs k-2
  have lb : sumList excess ks=4 := b
  have point (k : LinVec) (_ : k∈ks) : 2*isQuad rs k≤excess k := by
    by_cases hi : 4≤degree rs k <;> simp [isQuad,excess,b2n,hi] <;> omega
  have le := sumList_le _ _ ks point
  rw [scale,lc,lb] at le
  have e : C rs ks=2 := by omega
  refine ⟨e,fun k hk => ?_⟩
  have eq := point_eq ks _ _ point (by rw [scale,lc,e,lb]; decide) k hk
  have pos := used k hk
  by_cases hi : 4≤degree rs k <;> simp [isQuad,excess,b2n,hi] at eq <;> omega

private theorem sum_caps (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (p : rs.length=40) (d : ks.length=44) (c : C rs ks=2)
    (shape : ∀ k∈ks, degree rs k=1 ∨ degree rs k=2 ∨ degree rs k=4) :
    sumList (fun k => cap (degree rs k)) ks=486 := by
  have eq := sum_congr ks (fun k => cap (degree rs k)+5*isQuad rs k)
    (fun k => 4+4*degree rs k) (by
      intro k hk
      rcases shape k hk with h|h|h <;> simp [h,isQuad,cap,b2n])
  have lc : sumList (isQuad rs) ks=C rs ks := count_indicator _ _
  have ld : sumList (degree rs) ks=2*rs.length := degree_total ks rs nd hk
  rw [sumList_add,sumList_add,scale,scale,lc,ld,sumList_const,p,d,c] at eq
  omega

private theorem support_floor (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (f : F) (pos : 0<f.val) : 32≤size rs ks f := by
  obtain ⟨_,hab,hba⟩ := f16Mat_invertible f pos
  apply invertible_mat4_imDim_32 hab hba
  intro i
  rw [←he]
  exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks hk) i

set_option maxHeartbeats 2000000 in
/-- The tight 40-product, 44-direction profile with two major and two near
characters cannot occur on a common physical graph. -/
theorem impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (hh : (AllLeafFailures.high rs ks).length=2)
    (hu : (AllLeafFailures.near rs ks).length=2) : False := by
  obtain ⟨_,freq,vis,_,tight,_⟩ := leaf_profile rs ks nd he hk used 2 c
  rw [p,d,hh,hu] at vis tight
  have b : B rs ks=4 := by omega
  have ⟨ce,shape⟩ := quad_shape rs ks used b c
  have caps := sum_caps rs ks nd hk p d ce shape
  have full : ∀ k∈ks, 4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15 :=
    (tight (by omega)).1
  let n := size rs ks
  let lo := fun f : F => (if f=0 then 0 else 32) +
    2*b2n (decide (34≤n f)) + b2n (decide (n f=33))
  have le (f : F) (_ : f∈finList 16) : lo f≤n f := by
    by_cases z : f=0
    · subst f
      by_cases a : 34≤n 0 <;> by_cases m : n 0=33 <;> simp [lo,b2n,a,m] <;> omega
    · have rank := support_floor rs ks he hk f (Nat.pos_of_ne_zero (fun h => z (Fin.ext h)))
      change 32≤n f at rank
      by_cases a : 34≤n f <;> by_cases m : n f=33 <;> simp [lo,b2n,z,a,m] <;> omega
  have los : sumList lo (finList 16)=486 := by
    have base : sumList (fun f : F => if f=0 then 0 else 32) (finList 16)=480 := by decide
    have high : (major n).length=2 := (congrArg List.length (high_eq rs ks nd)).symm.trans hh
    have nearCount : (near n).length=2 := (congrArg List.length (near_eq rs ks nd)).symm.trans hu
    simp only [lo,sumList_add,scale,count_indicator,base]
    change 480 + 2*(major n).length + (near n).length = 486
    rw [high,nearCount]
  have his : sumList n (finList 16)≤486 := by
    change sumList (fun f => (active rs f ks).length) (finList 16)≤486
    rw [incidence_total ks rs nd,←caps]
    exact sumList_le _ _ _ (fun k _ => weight_le (tags rs k))
  have support (f : F) (pos : 0<f.val) : n f=32 ∨ n f=33 ∨ n f=34 := by
    have e := point_eq (finList 16) lo n le (by omega) f (mem_finList f)
    have ne : f≠0 := fun h => by subst f; contradiction
    by_cases a : 34≤n f <;> by_cases m : n f=33 <;> simp [lo,b2n,ne,a,m] at e <;> omega
  have parity := near_even rs ks nd support (fun k hk => by
    rcases shape k hk with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (full k hk (by omega))))
  generalize eu : AllLeafFailures.near rs ks = u at hu parity
  cases u with
  | nil => simp at hu
  | cons a rest =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hu)
    have ndU : ([a,b] : List F).Nodup := eu ▸ List.filter_sublist.nodup (by decide)
    have ne : a≠b := by simpa using ndU
    have tab : (finList 16).all (fun a => (finList 16).all (fun b =>
        decide (a=b) || (finList 4).any (fun j => charBit a (coord j) != charBit b (coord j))))=true := by decide
    have different := forall_fin_of_all _ (forall_fin_of_all _ tab a) b
    simp only [decide_eq_false ne,Bool.false_or,List.any_eq_true] at different
    obtain ⟨j,_,bit⟩ := different
    have even := parity j
    cases ha : charBit a (coord j) <;> cases hb : charBit b (coord j) <;>
      simp [ha,hb,sumList,b2n] at bit even

end Matmul4x4.Proofs.TightNearPair
