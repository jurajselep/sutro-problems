import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.RankLossBranch

namespace Matmul4x4.Proofs.NearFamilyParity
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency
open EndpointStarBudget GlobalEndpointBudget ContractedEndpointBudget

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

private def cut (t : F) := (finList 16).filter (fun f => charBit f t)
private def cutWeight (t : F) (ts : List F) :=
  sumList (fun f => b2n (ts.any (charBit f))) (cut t)

private theorem bit_zero : (finList 16).all (fun t => decide (charBit 0 t=false))=true := by decide

private theorem cut_even (t : F) (ts : List F)
    (d : ts.length=1 ∨ ts.length=2 ∨ (ts.length=4 ∧ weight ts=15)) :
    cutWeight t ts % 2=0 := by
  rcases d with h|h|⟨_,h⟩
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    have tab : (finList 16).all (fun t => (finList 16).all (fun a =>
      decide (cutWeight t [a] % 2=0)))=true := by decide
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ tab t) a)
  · cases ts with
    | nil => simp at h
    | cons a ts =>
      have len : ts.length=1 := by simpa using h
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
      have tab : (finList 16).all (fun t => (finList 16).all (fun a => (finList 16).all (fun b =>
        decide (cutWeight t [a,b] % 2=0))))=true := by
        set_option maxRecDepth 16384 in
        set_option maxHeartbeats 6000000 in decide
      exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
        (forall_fin_of_all _ tab t) a) b)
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

/-- With only sizes 32 and 33, stars of degrees one, two, and full-rank four
force an even number of near characters in every affine hyperplane f·t=1. -/
theorem near_even (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (support : ∀ f : F, 0<f.val → size rs ks f=32 ∨ size rs ks f=33)
    (stars : ∀ k∈ks, degree rs k=1 ∨ degree rs k=2 ∨
      (degree rs k=4 ∧ weight (tags rs k)=15)) (t : F) :
    sumList (fun f => b2n (charBit f t)) (AllLeafFailures.near rs ks) % 2=0 := by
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
    (fun k hk => cut_even t _ (stars k hk))
  rw [←sums] at leftEven
  let mid := fun f => decide (0<f.val ∧ size rs ks f=33)
  have eq : sumList (size rs ks) (cut t) = sumList (fun f => 32+b2n (mid f)) (cut t) := by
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
    rcases support f pos with h|h <;> simp [mid,h,pos,b2n]
  have comm :
      sumList (fun f => b2n (mid f)) (cut t) =
      sumList (fun f => b2n (charBit f t)) (AllLeafFailures.near rs ks) := by
    rw [cut,AllLeafFailures.near,filter_sum,filter_sum]
    apply sum_congr
    intro f _
    change (if charBit f t then b2n (mid f) else 0) =
      (if mid f then b2n (charBit f t) else 0)
    cases charBit f t <;> cases mid f <;> decide
  rw [eq,sumList_add,sumList_const,comm] at leftEven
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

/-- Exclude the zero-major, branch-four cap-448 profile of 40 products,
44 distinct endpoints and at least two frequent endpoints. -/
theorem zero_major_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (b : B rs ks=4) (z : Z rs ks=0) (high : (AllLeafFailures.high rs ks).length=0) :
    False := by
  let u := AllLeafFailures.near rs ks
  let fails := sumList (AllLeafFailures.misses rs ks) u
  let br := fun k => sumList (fun f => RankLossBranch.degree (tags rs k) f-2) u
  let loss := fun k => cap (degree rs k)-weight (tags rs k)
  have ⟨ce,shape⟩ := quad_shape rs ks used b c
  have caps := sum_caps rs ks nd hk p d ce shape
  have ⟨inc,_,vis,_,_,demand⟩ := leaf_profile rs ks nd he hk used 2 c
  rw [p,d,b] at inc
  rw [p,d,b,z,high] at vis
  have nn : N rs ks=32 := by omega
  rw [d,z,high,nn] at demand
  change 24≤fails at demand
  have umax : u.length≤6 := by simpa [u] using (show (AllLeafFailures.near rs ks).length≤6 by omega)
  have lobr : fails ≤ 2*u.length+sumList br ks := by
    have h := (AllLeafFailures.double_count rs ks he hk).2
    change _ ≤ sumList (fun f => 2+sumList (fun i =>
      PhysicalCharacterBudget.selectedDegree (active rs f ks) f rs i-2)
      (finList (active rs f ks).length)) u at h
    simpa only [selected_total ks rs nd,sumList_add,sumList_const,swap u ks,br,RankLossBranch.degree] using h
  have totalLoss : sumList loss ks+sumList (fun k => weight (tags rs k)) ks=486 := by
    rw [←caps,←sumList_add]
    apply sum_congr
    intro k _
    have le := weight_le (tags rs k)
    change (cap (degree rs k)-weight (tags rs k))+weight (tags rs k)=cap (degree rs k)
    exact Nat.sub_add_cancel le
  have wt := active_floor (size rs ks) (support_floor rs ks he hk)
  unfold size at wt
  rw [←near_eq rs ks nd,←high_eq rs ks nd,high,incidence_total ks rs nd] at wt
  have lossBound : sumList loss ks+u.length≤6 := by
    change 480+2*0+u.length≤_ at wt
    omega
  have isQuadSum : sumList (isQuad rs) ks=2 := (count_indicator _ _).trans ce
  have nod : u.Nodup := List.filter_sublist.nodup (by decide)
  have onlySmall (k : LinVec) (h : degree rs k≤2) : br k=0 := by
    apply Nat.le_zero.mp
    have hb := sumList_le (fun f => RankLossBranch.degree (tags rs k) f-2)
      (fun _ => 0) u (by
        intro f _
        have bound : RankLossBranch.degree (tags rs k) f ≤ degree rs k := List.length_filter_le _ _
        omega)
    simpa only [sumList_const,Nat.zero_mul] using hb
  by_cases six : u.length=6
  · have tight : ∀ k∈ks, weight (tags rs k)=cap (degree rs k) := by
      apply local_saturation ks rs nd he hk
      dsimp only
      rw [←near_eq rs ks nd,←high_eq rs ks nd,high]
      change sumList (fun k => cap (degree rs k)) ks ≤ 480+2*0+u.length
      rw [caps]
      omega
    have support (f : F) (pos : 0<f.val) : size rs ks f=32 ∨ size rs ks f=33 := by
      have low := support_floor rs ks he hk f pos
      have hi : ¬34≤size rs ks f := by
        intro g
        have mem : f∈AllLeafFailures.high rs ks := List.mem_filter.mpr ⟨mem_finList _,
          decide_eq_true ⟨pos,g⟩⟩
        rw [List.length_eq_zero_iff.mp high] at mem
        simp at mem
      omega
    have ev := near_even rs ks nd support (fun k hk => by
      rcases shape k hk with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h,by simpa [h,cap] using tight k hk⟩))
    have branch := sumList_le br (fun k => 5*isQuad rs k) ks (by
      intro k hk
      rcases shape k hk with h|h|h
      · simp [onlySmall k (by omega),isQuad,h,b2n]
      · simp [onlySmall k (by omega),isQuad,h,b2n]
      · have full : weight (tags rs k)=15 := by simpa [h,cap] using tight k hk
        have fine := RankLossBranch.parity_four_sum (tags rs k) u h nod full six
          (fun f hf => (of_decide_eq_true (List.mem_filter.mp hf).2 : 0<f.val ∧ _).1) ev
        simpa [isQuad,h,b2n,br] using fine)
    rw [scale,isQuadSum] at branch
    omega
  · have branch := sumList_le br (fun k => (u.length+1)*isQuad rs k+loss k) ks (by
      intro k hk
      rcases shape k hk with h|h|h
      · simp [onlySmall k (by omega),isQuad,h,b2n]
      · simp [onlySmall k (by omega),isQuad,h,b2n]
      · have fine := RankLossBranch.four_sum (tags rs k) u h nod
        have w := weight_le (tags rs k)
        change weight (tags rs k)≤cap (degree rs k) at w
        have x : br k ≤ u.length+(16-weight (tags rs k)) :=
          Nat.le_trans (Nat.le_trans fine (Nat.min_le_right _ _)) (Nat.min_le_left _ _)
        simp only [h,cap] at w
        have iq : isQuad rs k=1 := by simp [isQuad,h,b2n]
        rw [iq,Nat.mul_one]
        change br k ≤ u.length+1+(cap (degree rs k)-weight (tags rs k))
        rw [h]
        change br k ≤ u.length+1+(15-weight (tags rs k))
        omega)
    rw [sumList_add,scale,isQuadSum] at branch
    omega

/-- The zero-major slice of the family is impossible without presupposing its
branch excess or its zero-tag count from the finite frontier census. -/
theorem family_zero_major_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (high : (AllLeafFailures.high rs ks).length=0) : False := by
  obtain ⟨inc,freq,vis,cap,tight,demand⟩ := leaf_profile rs ks nd he hk used 2 c
  rw [p,d] at inc
  rw [p,d,high] at vis tight
  rw [d,high] at demand
  have z : Z rs ks=0 := by omega
  rw [z] at vis tight demand
  have branches : B rs ks=4 ∨ B rs ks=5 ∨ B rs ks=6 ∨ B rs ks=7 := by omega
  rcases branches with b|b|b|b
  · exact zero_major_impossible rs ks nd he hk used p d c b z high
  · rw [b] at inc vis cap tight
    by_cases near : (AllLeafFailures.near rs ks).length=4
    · have h := (tight (by omega)).2 (by omega)
      rw [near] at h
      omega
    · omega
  · rw [b] at inc vis cap
    omega
  · rw [b] at inc vis cap
    omega

end Matmul4x4.Proofs.NearFamilyParity
