import Matmul4x4.Proofs.TwoMajorEndpointCut
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.Proofs.DistinctNearLeaves
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open EndpointStarBudget GlobalEndpointBudget InverseLeaf SharedImageLeaf
open PhysicalCharacterBudget ConnectedLeafBudget
section
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem reachJoin {es : List (V × V)} {a b c : V} (ha : Reach es a b)
    (hb : Reach es b c) : Reach es a c := by
  induction hb with
  | here => exact ha
  | step _ e ih => exact ih.step e

omit [DecidableEq V] in
private theorem reachFlip {es : List (V × V)} {a b : V} (h : Reach es a b) :
    Reach es b a := by
  induction h with
  | here => exact .here
  | step _ e ih => exact reachJoin (Reach.here.step e.symm) ih

private theorem degree_filter (p : V × V → Bool) (es : List (V × V)) (v : V)
    (keep : ∀ e ∈ es, v=e.1 ∨ v=e.2 → p e = true) : degree (es.filter p) v = degree es v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun f hf => keep f (.tail _ hf))
    by_cases hp : p e = true
    · simp only [List.filter, hp]
      change _ + degree (es.filter p) v = _ + degree es v
      rw [ht]
    · have hel : v ≠ e.1 := fun h => hp (keep e (.head _) (Or.inl h))
      have her : v ≠ e.2 := fun h => hp (keep e (.head _) (Or.inr h))
      simp only [List.filter, hp]
      rw [ht]
      simp [degree, hel, her]

private theorem rooted_budget (ambient : List V) (es : List (V × V))
    (nd : ambient.Nodup) (ends : ∀ e ∈ es, e.1 ∈ ambient ∧ e.2 ∈ ambient)
    (root : V) (failed : List V) (nf : failed.Nodup)
    (hf : ∀ v ∈ failed, v ∈ ambient ∧ Reach es root v ∧ degree es v = 1)
    (physical : V → Nat) (hd : ∀ v ∈ ambient, Reach es root v → degree es v ≤ physical v) :
    failed.length ≤ 2+sumList (fun v => physical v-2) ambient := by
  classical
  let vs := ambient.filter (fun v => decide (Reach es root v))
  let edges := es.filter (fun e => decide (Reach es root e.1))
  have vertex (v : V) : v ∈ vs ↔ v ∈ ambient ∧ Reach es root v := by simp [vs]
  have edge (e : V × V) : e ∈ edges ↔ e ∈ es ∧ Reach es root e.1 := by simp [edges]
  have reach (v : V) (h : Reach es root v) : Reach edges root v := by
    induction h with
    | here => exact .here
    | @step a b ha adj ih =>
      rcases adj with hb | hb
      · exact ih.step (Or.inl ((edge _).mpr ⟨hb,ha⟩))
      · exact ih.step (Or.inr ((edge _).mpr ⟨hb,ha.step (Or.inr hb)⟩))
  have ec (e : V × V) (he : e ∈ edges) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    obtain ⟨hm,ha⟩ := (edge _).mp he
    obtain ⟨hl,hr⟩ := ends _ hm
    exact ⟨(vertex _).mpr ⟨hl,ha⟩,(vertex _).mpr ⟨hr,ha.step (Or.inl hm)⟩⟩
  have deg (v : V) (hv : v ∈ vs) : degree edges v = degree es v := by
    apply degree_filter
    intro e he h
    apply decide_eq_true
    have hrv := ((vertex v).mp hv).2
    rcases h with h | h
    · exact h ▸ hrv
    · exact (h ▸ hrv : Reach es root e.2).step (Or.inr he)
  apply component_leaf_budget vs edges (List.filter_sublist.nodup nd) ec
    (connected_of_reach _ _ (fun a ha b hb =>
      reachJoin (reachFlip (reach a ((vertex a).mp ha).2)) (reach b ((vertex b).mp hb).2)))
    failed ambient nf
  · intro v hv
    obtain ⟨ha,hr,h1⟩ := hf v hv
    have hm := (vertex v).mpr ⟨ha,hr⟩
    exact ⟨hm,(deg v hm).trans h1⟩
  · exact fun v h => ((vertex v).mp h).1
  · exact fun v h => (deg v h) ▸ hd v ((vertex v).mp h).1 ((vertex v).mp h).2

end

private theorem parity_filter {V : Type} (vs : List V) (z keep : V → Bool) :
    parityOn z (vs.filter keep) = parity vs (fun i => keep i && z i) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases hm : keep v with
    | false => simp [hm,ih,false_bxor]
    | true =>
      simp only [List.filter, hm, parityOn, parity_cons, Bool.true_and, ih]
      cases z v <;> cases parity vs (fun i => keep i && z i) <;> rfl

private theorem matrix_root {n : Nat} (len : n=33) (f : Fin 16) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n)
    (hs : ∀ i j, M i j=M j i) (diag : ∀ i, M i i=false)
    (fact : mul X (mul M (transpose X))=omegaMat4 (f16Mat f))
    (es : List (Fin n × Fin n))
    (hedge : ∀ i j, M i j=true → (i,j) ∈ es ∨ (j,i) ∈ es) :
    ∃ root : Fin n, ∀ i j, (∀ k, M i k=(j==k)) →
      pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i))=false →
      Reach es root i := by
  subst n
  have right (v) : act X (act M (act (transpose X) (applyForm (invForm f) v)))=v := by
    rw [act_mul M (transpose X),act_mul X,fact]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v)=v
    rw [←form_eq]
    exact apply_inverse f hf v
  obtain ⟨w,root,hw,hz,_⟩ := NullConfinement.one_null M X (invForm f) hs diag right
  let ns := fun a => (finList 33).filter (fun j => M j a)
  have acteq (z : Cube 33) (a : Fin 33) :
      parityOn z (ns a) = act (transpose M) z a := parity_filter _ _ _
  refine ⟨root,fun i j row miss => ?_⟩
  apply root_reaches_support es ns (fun a b h => (hedge b a (List.mem_filter.mp h).2).symm) root w hw
  · intro a
    rw [acteq,hz]
  · intro y hy hp
    have hny : act (transpose M) y = fun _ => false := funext fun a => (acteq y a).symm.trans (hy a)
    funext k
    simpa [hp] using NullConfinement.null_unique M X (invForm f) w root hw hz right y hny k
  · cases h : w i with
    | true => rfl
    | false =>
      have hit := leaf_of_zero_kernel_bit M X (invForm f) w root i j hw hz right row h
      rw [miss] at hit
      contradiction

variable [DecidableEq LinVec]

def fullEdges (rs : List Row) := rs.map (fun r => (r.u,r.v))

theorem full_degree (rs : List Row) (x : LinVec) :
    degree (fullEdges rs) x = ContractedEndpointBudget.degree rs x := by
  rw [ContractedEndpointBudget.degree_eq]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ((if x=r.u then 1 else 0)+(if x=r.v then 1 else 0)) + degree (fullEdges rs) x =
      ((if r.u=x then 1 else 0) + (if r.v=x then 1 else 0)) + AllLeafFailures.degree rs x
    rw [ih]
    simp only [eq_comm (a := x)]

private theorem get_index (ks : List LinVec) (x : LinVec) (hx : x∈ks) :
    ks.get (index ks x hx)=x := direction_index ks x hx

private theorem raw_lift (rs : List Row) (ks : List LinVec) (f : Fin 16)
    (i j : Fin ks.length) (h : (i,j)∈rawEdges ks f rs) :
    (ks.get i,ks.get j)∈fullEdges rs := by
  obtain ⟨r,hr,hm⟩ := List.mem_filterMap.mp h
  unfold rawEdge at hm
  split at hm
  · rename_i lit
    obtain ⟨iu,iv⟩ := Prod.mk.inj (Option.some.inj hm)
    exact List.mem_map.mpr ⟨r,hr,by
      rw [←iu,←iv,get_index,get_index]⟩
  · contradiction

omit [DecidableEq LinVec] in
private theorem reach_map {V W : Type} {es : List (V × V)} {edges : List (W × W)} (g : V → W)
    (emb : ∀ a b, (a,b)∈es → (g a,g b)∈edges) {a b : V} (h : Reach es a b) :
    Reach edges (g a) (g b) := by
  induction h with
  | here => exact .here
  | step _ e ih => exact ih.step (e.elim (fun h => Or.inl (emb _ _ h))
      (fun h => Or.inr (emb _ _ h)))

theorem near_root (rs : List Row) (ks : List LinVec) (f : Fin 16)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (hn : f∈AllLeafFailures.near rs ks) :
    ∃ root, ∀ x∈AllLeafFailures.leaves rs ks, AllLeafFailures.fails rs f x=true →
      Reach (fullEdges rs) root x := by
  let activeKs := active rs f ks
  have ⟨hf,len⟩ : 0<f.val ∧ activeKs.length=33 :=
    of_decide_eq_true (List.mem_filter.mp hn).2
  let hc := active_cover rs f ks cover
  obtain ⟨root,hr⟩ := matrix_root len f hf (adjacency activeKs f rs) (directions activeKs)
    (symmetric _ _ _) (diagonal_zero _ _ _) ((factorization _ _ _ hc).trans (he f))
    (rawEdges activeKs f rs) (raw_edge_support _ _ _ hc)
  refine ⟨activeKs.get root,fun x hx bad => ?_⟩
  obtain ⟨_,l,hl⟩ := (AllLeafFailures.mem_leaves rs ks x).mp hx
  rw [AllLeafFailures.fails, AllLeafFailures.label_eq rs x l hl] at bad
  obtain ⟨_,ne,pre,r,post,eq,tag,ori,alone⟩ := hl
  obtain ⟨lit,miss⟩ := Bool.and_eq_true_iff.mp bad
  have lit' : charBit f r.tag=true := tag ▸ lit
  have miss' : pairing l.partner (applyForm (invForm f) x)=false := by simpa using miss
  have hrm : r∈rs := eq ▸ List.mem_append_right _ (.head _)
  obtain ⟨hu,hv⟩ := hc r hrm lit'
  have ha : x∈activeKs := ori.elim (fun h => h.1 ▸ hu) (fun h => h.2 ▸ hv)
  have hb : l.partner∈activeKs := ori.elim (fun h => h.2 ▸ hv) (fun h => h.1 ▸ hu)
  have unit := physical_leaf_row activeKs f pre r post x l.partner ha hb ne lit' ori (fun s hs _ => alone s hs)
  have hit := hr (index activeKs x ha) (index activeKs l.partner hb) (by simpa only [eq] using unit) (by
    change pairing (activeKs.get (index activeKs l.partner hb))
      (applyForm (invForm f) (activeKs.get (index activeKs x ha)))=false
    simpa only [get_index] using miss')
  have lift := reach_map activeKs.get (raw_lift rs activeKs f) hit
  simpa only [get_index] using lift

open ContractedEndpointBudget (B C N Z leaf_profile leaf_lower)
open AllLeafFailures (leaves fails near high leaf_near_min)

private theorem two_hubs (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (hb : B rs ks=4) (hc : 2≤C rs ks) :
    ∃ a∈ks, ∃ b∈ks, a≠b ∧ ∀ x∈ks,
      if x=a ∨ x=b then degree (fullEdges rs) x=4 else degree (fullEdges rs) x≤2 := by
  let large := fun x => decide (4≤ContractedEndpointBudget.degree rs x)
  have cnt : sumList (fun x => b2n (large x)) ks=C rs ks := count_indicator ks large
  let extra := fun x => ContractedEndpointBudget.degree rs x-2
  have p (x : LinVec) : b2n (large x)+b2n (large x) ≤ extra x := by
    by_cases h : 4≤ContractedEndpointBudget.degree rs x <;>
      simp [large,h,b2n,extra] <;> omega
  have s := sumList_le _ _ ks (fun x _ => p x)
  rw [sumList_add,cnt] at s
  change _ ≤ B rs ks at s
  have c2 : C rs ks=2 := by omega
  have le : sumList extra ks ≤ sumList (fun x => b2n (large x)+b2n (large x)) ks := by
    rw [sumList_add,cnt,c2]
    change B rs ks≤_
    omega
  have each := point_eq ks _ _ (fun x _ => p x) le
  have len : (ks.filter large).length=2 := c2
  obtain ⟨a,b,eq⟩ : ∃ a b, ks.filter large=[a,b] := by
    cases h : ks.filter large with
    | nil => simp [h] at len
    | cons a xs =>
      have one : xs.length=1 := by simp [h] at len; omega
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp one
      exact ⟨a,b,rfl⟩
  have ma : a∈ks := (List.mem_filter.mp (show a∈ks.filter large by simp [eq])).1
  have mb : b∈ks := (List.mem_filter.mp (show b∈ks.filter large by simp [eq])).1
  have hn : [a,b].Nodup := eq ▸ List.filter_sublist.nodup nd
  refine ⟨a,ma,b,mb,by simpa using hn,?_⟩
  intro x hx
  have iff : large x=true ↔ x=a ∨ x=b := by
    have m : x∈ks.filter large ↔ x=a ∨ x=b := by simp [eq]
    simpa [List.mem_filter,hx] using m
  have val := each x hx
  rw [full_degree]
  by_cases h : x=a ∨ x=b
  · simp [h,iff.mpr h,b2n,extra] at *
    omega
  · have off : large x=false := Bool.eq_false_iff.mpr (fun e => h (iff.mp e))
    simp [h,off,b2n,extra] at *
    omega

omit [DecidableEq LinVec] in
private theorem sum_two [DecidableEq V] (xs : List V) (nd : xs.Nodup) (a b : V) :
    sumList (fun x => (if x=a then 2 else 0)+(if x=b then 2 else 0)) xs ≤ 4 := by
  have one (a : V) : sumList (fun x => if x=a then 2 else 0) xs ≤ 2 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
      by_cases h : x=a
      · subst x
        have flat : sumList (fun x => if x=a then 2 else 0) xs ≤ 0 :=
          by
            have cap := sumList_le (fun x => if x=a then 2 else 0) (fun _ => 0) xs (fun y hy => by
              have ne : y≠a := fun e => notin (e ▸ hy)
              simp [ne])
            simpa [sumList_const] using cap
        simp only [sumList_cons, ite_true]
        omega
      · simp [h,ih nd']
  rw [sumList_add]
  have aa := one a
  have bb := one b
  omega

/-- With two degree-four hubs, at most eight distinct live leaves belong to
components meeting a hub. Away from those components, each near character
can cover at most two further leaves. -/
theorem distinct_leaf_bound (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (hb : B rs ks=4) (hc : 2≤C rs ks) (hh : (high rs ks).length=1) :
    (leaves rs ks).length ≤ 8+2*(near rs ks).length := by
  classical
  obtain ⟨a,ha,b,hb',ne,profile⟩ := two_hubs rs ks nd hb hc
  let es := fullEdges rs
  let ls := leaves rs ks
  let hub := fun x => Reach es a x ∨ Reach es b x
  let charged := ls.filter (fun x => decide (hub x))
  let outside := fun f => ls.filter (fun x => decide (¬hub x) && fails rs f x)
  have endpoints (e : LinVec × LinVec) (hm : e∈es) : e.1∈ks ∧ e.2∈ks := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    exact cover r hr
  have phys (x) (hx : x∈ls) : x∈ks ∧ degree es x=1 := by
    obtain ⟨hm,l,hl⟩ := (AllLeafFailures.mem_leaves rs ks x).mp hx
    have op := (AllLeafFailures.operational_leaf rs ks x).mp hx
    exact ⟨hm,by rw [full_degree,ContractedEndpointBudget.degree_eq]; exact op.2.1⟩
  have comp (r : LinVec) (xs : List LinVec) (hn : xs.Nodup)
      (sub : ∀ x∈xs, x∈ls ∧ Reach es r x) (allow : LinVec → Nat)
      (bd : ∀ x∈ks, Reach es r x → degree es x≤allow x) :
      xs.length ≤ 2+sumList (fun x => allow x-2) ks :=
    rooted_budget ks es nd endpoints r xs hn
      (fun x hx => ⟨(phys x (sub x hx).1).1,(sub x hx).2,(phys x (sub x hx).1).2⟩) allow bd
  have nls := AllLeafFailures.leaves_nodup rs ks
  have chargedCap : charged.length≤8 := by
    by_cases joined : Reach es a b
    · let allow := fun x : LinVec => 2 + ((if x=a then 2 else 0)+(if x=b then 2 else 0))
      have bound := comp a charged (List.filter_sublist.nodup nls)
        (fun x hx => by
          obtain ⟨hm,h⟩ := List.mem_filter.mp hx
          exact ⟨hm,(of_decide_eq_true h : hub x).elim id (reachJoin joined)⟩)
        allow (fun x hx _ => by
          have p := profile x hx
          change (if x=a ∨ x=b then degree es x=4 else degree es x≤2) at p
          by_cases h : x=a
          · simp [h,allow] at p ⊢
            omega
          · by_cases j : x=b <;> simp [h,j,allow] at p ⊢ <;> omega)
      simp only [allow, Nat.add_sub_cancel_left] at bound
      have total := sum_two ks nd a b
      omega
    · let la := ls.filter (fun x => decide (Reach es a x))
      let lb := ls.filter (fun x => decide (Reach es b x))
      have one (u v : LinVec) (apart : ¬Reach es u v)
          (p : ∀ x∈ks, if x=u ∨ x=v then degree es x=4 else degree es x≤2) :
          (ls.filter (fun x => decide (Reach es u x))).length≤4 := by
        let allow := fun x : LinVec => 2 + ((if x=u then 2 else 0)+(if x=u then 0 else 0))
        have bound := comp u (ls.filter (fun x => decide (Reach es u x))) (List.filter_sublist.nodup nls)
          (fun x hx => by simpa only [List.mem_filter,decide_eq_true_eq] using hx)
          allow (fun x hx hr => by
            have pv : x≠v := fun h => apart (h ▸ hr)
            have d := p x hx
            by_cases h : x=u <;> simp [h,pv,allow] at d ⊢ <;> omega)
        simp only [allow, Nat.add_sub_cancel_left, ite_self, Nat.add_zero] at bound
        have total := sum_two ks nd u u
        rw [sumList_add] at total
        omega
      have ma := one a b joined profile
      have mb := one b a (fun e => joined (reachFlip e)) (by simpa [or_comm] using profile)
      change la.length≤4 at ma
      change lb.length≤4 at mb
      have total : charged.length≤la.length+lb.length := by
        rw [←List.length_append]
        apply (List.filter_sublist.nodup nls).length_le_of_subset
        intro x hx
        obtain ⟨hm,h⟩ := List.mem_filter.mp hx
        exact List.mem_append.mpr ((of_decide_eq_true h : hub x).imp
          (fun r => List.mem_filter.mpr ⟨hm,decide_eq_true r⟩)
          (fun r => List.mem_filter.mpr ⟨hm,decide_eq_true r⟩))
      omega
  have outsideCap (f) (hf : f∈near rs ks) : (outside f).length≤2 := by
    obtain ⟨root,hr⟩ := near_root rs ks f he cover hf
    by_cases empty : outside f=[]
    · simp [empty]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
    have data (x) (hx : x∈outside f) : x∈ls ∧ ¬hub x ∧ fails rs f x=true := by
      simpa [outside] using hx
    obtain ⟨hm,no,miss⟩ := data x hx
    have rootx := hr x hm miss
    have bound := comp root (outside f) (List.filter_sublist.nodup nls)
      (fun y hy => ⟨(data y hy).1,hr y (data y hy).1 (data y hy).2.2⟩)
      (fun _ => 2) (fun y hy ry => by
        have nf : ¬hub y := fun h => no (h.imp
          (fun e => reachJoin e (reachJoin (reachFlip ry) rootx))
          (fun e => reachJoin e (reachJoin (reachFlip ry) rootx)))
        have ney : ¬(y=a ∨ y=b) := fun h => nf (h.elim
          (fun e => Or.inl (e.symm ▸ Reach.here)) (fun e => Or.inr (e.symm ▸ Reach.here)))
        simpa [ney] using profile y hy)
    simpa [sumList_const] using bound
  have lower : ls.length ≤ (charged ++ (near rs ks).flatMap outside).length := by
    apply nls.length_le_of_subset
    intro x hx
    apply List.mem_append.mpr
    by_cases hit : hub x
    · left
      exact List.mem_filter.mpr ⟨hx,decide_eq_true hit⟩
    · right
      have min := leaf_near_min rs ks x he cover hx
      rw [hh] at min
      have nz : ((near rs ks).filter (fun f => fails rs f x)) ≠ [] := by
        intro empty
        have en := count_indicator (near rs ks) (fun f => fails rs f x)
        rw [empty] at en
        simp at en
        omega
      obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ nz
      obtain ⟨hn,bad⟩ := List.mem_filter.mp hf
      exact List.mem_flatMap.mpr ⟨f,hn,List.mem_filter.mpr ⟨hx,by simp [hit,bad]⟩⟩
  have lengthFlat (xs : List (Fin 16)) : (xs.flatMap outside).length=sumList (fun f => (outside f).length) xs := by
    induction xs <;> simp [*]
  change ls.length≤_
  rw [List.length_append,lengthFlat] at lower
  have out := sumList_le _ _ (near rs ks) outsideCap
  rw [sumList_const] at out
  omega

omit [DecidableEq LinVec] in
private theorem scalar_profile (b n h u z f : Nat)
    (total : 46+n+b=78) (freq : 4≤b)
    (vis : 480+2*h+u+2*b+2+8*z≤496)
    (cap : f≤(2+b)*u)
    (tight : 480+2*h+u+2*b+2+8*z=496 → 0<u → f+2*(u-1)≤(2+b)*u)
    (lo : (46-n-z)*(2-h)≤f)
    (two : h=2 → 226≤6*n+b+4*f)
    (three : h=3 → 32≤n+f) :
    b=4 ∧ h=1 ∧ z=0 ∧ u≤4 := by
  have hb : b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases hb with rfl|rfl|rfl|rfl <;>
    rcases hh with rfl|rfl|rfl|rfl
  all_goals try have two' := two rfl
  all_goals try have three' := three rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.mul_zero,Nat.mul_one,Nat.reduceMul,true_and] at *
  all_goals first
    | omega
    | have eq : 490+u+8*z=496 := by omega
      have refined := tight (by omega) (by omega)
      omega

/-- Excludes the cost-449 frontier's 39-product, 46-direction family with at least
two frequent directions, on the exact shared physical rows. -/
theorem exclude_39_46 (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (p : rs.length=39) (d : ks.length=46) (hc : 2≤C rs ks) : False := by
  obtain ⟨total,freq,vis,cap,tight,lo⟩ := leaf_profile rs ks nd he cover used 2 hc
  rw [p,d] at total vis tight
  rw [d] at lo
  have cuts := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
  dsimp only at cuts
  rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at cuts
  have two (hh : (high rs ks).length=2) :
      226≤6*N rs ks+B rs ks+4*sumList (AllLeafFailures.misses rs ks) (near rs ks) := by
    have bound := TwoMajorEndpointCut.cut_budget rs ks nd he cover used hh
    omega
  obtain ⟨b,h,z,u⟩ := scalar_profile _ _ _ _ _ _ total freq vis cap
    (fun eq => (tight eq).2) lo two cuts.2.1
  have bound := distinct_leaf_bound rs ks nd he cover b hc h
  have count := leaf_lower ks rs nd used
  omega

#print axioms exclude_39_46
end Matmul4x4.Proofs.DistinctNearLeaves
