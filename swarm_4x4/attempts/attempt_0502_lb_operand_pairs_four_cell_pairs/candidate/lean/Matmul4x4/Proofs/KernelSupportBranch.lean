import Matmul4x4.Proofs.PhysicalBranchTotals

namespace Matmul4x4.Proofs.KernelSupportBranch
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf
open SharedImageLeaf ConnectedLeafBudget TaggedAdjacency PhysicalCharacterBudget
open GlobalEndpointBudget EndpointStarBudget

section PairGraph
variable {V : Type} [DecidableEq V]

private def pairs : List V → List (V × V)
  | a::b::xs => (a,b)::pairs xs
  | _ => []

private def countAt (v : V) (xs : List V) := sumList (fun a => if v=a then 1 else 0) xs

omit [DecidableEq V] in
private theorem pair_ends (xs : List V) (e : V × V) (he : e ∈ pairs xs) :
    e.1 ∈ xs ∧ e.2 ∈ xs := by
  match xs with
  | [] | [_] => simp [pairs] at he
  | a::b::xs =>
    rcases List.mem_cons.mp he with rfl | ht
    · simp
    · obtain ⟨h₁,h₂⟩ := pair_ends xs e ht
      exact ⟨.tail _ (.tail _ h₁), .tail _ (.tail _ h₂)⟩

omit [DecidableEq V] in
private theorem pair_parity (xs : List V) (keep : V → Bool)
    (even : parityOn (fun _ => true) xs = false)
    (same : ∀ e ∈ pairs xs, keep e.1=keep e.2) : parityOn keep xs = false := by
  match xs with
  | [] => rfl
  | [_] => contradiction
  | a::b::xs =>
    have h := same (a,b) (.head _)
    have ih := pair_parity xs keep (by simpa [parityOn] using even)
      (fun e he => same e (.tail _ he))
    simp only [parityOn,h,ih]
    cases keep b <;> rfl

private theorem pair_degree (xs : List V) (v : V) :
    degree (pairs xs) v ≤ countAt v xs := by
  match xs with
  | [] => exact Nat.le_refl _
  | [_] => exact Nat.zero_le _
  | a::b::xs =>
    have h := pair_degree xs v
    simp only [pairs,degree,countAt,sumList_cons] at h ⊢
    omega

omit [DecidableEq V] in
private theorem parityOn_filter {U : Type} (xs : List U) (p w : U → Bool) :
    parityOn w (xs.filter p) = parityOn (fun a => p a && w a) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,parityOn,ih]

private theorem degree_pairs_rows (vs : List V) (rows : V → List V) (v : V) :
    degree (vs.flatMap (fun j => pairs (rows j))) v ≤
      sumList (fun j => countAt v (rows j)) vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons a vs ih =>
    rw [List.flatMap_cons, sumList_cons]
    unfold degree
    rw [sumList_append]
    exact Nat.add_le_add (pair_degree (rows a) v) ih

/-- Pair up the support entries in each even kernel equation. The auxiliary graph
is connected because the indicator of any of its components is itself a kernel vector. -/
theorem paired_support_budget (vs : List V) (nd : vs.Nodup) (rows : V → List V)
    (w : V → Bool) (pivot : V) (hw : w pivot=true)
    (hnull : ∀ j ∈ vs, parityOn w (rows j)=false)
    (huniq : ∀ z : V → Bool, (∀ j ∈ vs, parityOn z (rows j)=false) → z pivot=true → z=w)
    (hr : ∀ j ∈ vs, rows j ⊆ vs)
    (failed : List V) (nf : failed.Nodup)
    (d : V → Nat)
    (hf : ∀ v ∈ failed, v ∈ vs ∧ w v=true ∧
      sumList (fun j => countAt v (rows j)) vs ≤ 1)
    (hd : ∀ v ∈ vs, sumList (fun j => countAt v (rows j)) vs ≤ d v) :
    failed.length ≤ 2 + sumList (fun v => d v-2) (vs.filter w) := by
  classical
  let support := vs.filter w
  let kept := fun j => (rows j).filter w
  let es := vs.flatMap (fun j => pairs (kept j))
  have ends (e : V × V) (he : e ∈ es) : e.1 ∈ support ∧ e.2 ∈ support := by
    obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp he
    obtain ⟨ha,hb⟩ := pair_ends _ _ hp
    exact ⟨List.mem_filter.mpr ⟨hr j hj (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩,
      List.mem_filter.mpr ⟨hr j hj (List.mem_filter.mp hb).1,(List.mem_filter.mp hb).2⟩⟩
  have connected : Connected support es := by
    rintro cut ⟨a,ha,hin⟩ ⟨b,hb,hout⟩
    apply Classical.byContradiction
    intro hn
    let keep : V → Bool := fun v => decide (v ∈ cut ↔ pivot ∈ cut)
    have keep_pivot : keep pivot=true := by simp [keep]
    have same (e) (he : e ∈ es) : keep e.1=keep e.2 := by
      have sameMem : e.1 ∈ cut ↔ e.2 ∈ cut :=
        ⟨fun h => Classical.byContradiction (fun nh => hn ⟨e,he,Or.inl ⟨h,nh⟩⟩),
         fun h => Classical.byContradiction (fun nh => hn ⟨e,he,Or.inr ⟨h,nh⟩⟩)⟩
      simp [keep,sameMem]
    let z : V → Bool := fun v => w v && keep v
    have hz (j) (hj : j ∈ vs) : parityOn z (rows j)=false := by
      rw [← parityOn_filter (rows j) w keep]
      apply pair_parity
      · simpa [kept,parityOn_filter] using hnull j hj
      · exact fun e he => same e (List.mem_flatMap.mpr ⟨j,hj,he⟩)
    have eq := huniq z hz (by simp [z,hw,keep_pivot])
    have atSupport (v) (hv : v ∈ support) : keep v=true := by
      simpa [z,(List.mem_filter.mp hv).2] using congrFun eq v
    have ea := of_decide_eq_true (atSupport a ha)
    have eb := of_decide_eq_true (atSupport b hb)
    exact hout (eb.mpr (ea.mp hin))
  have bound (v) : degree es v ≤ sumList (fun j => countAt v (rows j)) vs := by
    apply Nat.le_trans (degree_pairs_rows vs kept v)
    apply sumList_le
    intro j _
    have filter_le (xs : List V) : countAt v (xs.filter w) ≤ countAt v xs := by
      induction xs with
      | nil => exact Nat.le_refl _
      | cons a xs ih =>
        cases h : w a <;> simp [h,countAt,sumList_cons] at ih ⊢ <;> omega
    exact filter_le _
  have positive (v) (hv : v ∈ support) (other : ∃ u ∈ support, u ≠ v) : 0 < degree es v := by
    obtain ⟨u,hu,ne⟩ := other
    obtain ⟨e,he,hcut⟩ := connected [v] ⟨v,hv,by simp⟩ ⟨u,hu,by simpa using ne⟩
    have endpoint : v=e.1 ∨ v=e.2 := by
      rcases hcut with h | h
      · exact Or.inl (List.mem_singleton.mp h.1).symm
      · exact Or.inr (List.mem_singleton.mp h.1).symm
    have hit : 0 < (if v=e.1 then 1 else 0) + (if v=e.2 then 1 else 0) := by
      rcases endpoint with h | h <;> simp only [h,ite_true] <;> omega
    have found (xs : List (V × V)) (hm : e ∈ xs) : 1 ≤ degree xs v := by
      induction xs with
      | nil => cases hm
      | cons a xs ih =>
        rcases List.mem_cons.mp hm with rfl | ht
        · simp only [degree,sumList_cons]; omega
        · have h := ih ht
          simp only [degree,sumList_cons] at h ⊢
          omega
    exact found es he
  by_cases small : support.length ≤ 1
  · have h : failed.length ≤ support.length := nf.length_le_of_subset (fun v hv => List.mem_filter.mpr ⟨(hf v hv).1,(hf v hv).2.1⟩ :
        failed ⊆ support)
    change failed.length ≤ 2 + sumList (fun v => d v-2) support
    omega
  apply component_leaf_budget support es (List.filter_sublist.nodup nd) ends connected failed support nf
  · intro v hv
    obtain ⟨hm,hw,hb⟩ := hf v hv
    have hmem : v ∈ support := List.mem_filter.mpr ⟨hm,hw⟩
    have other : ∃ u ∈ support, u ≠ v := by
      apply Classical.byContradiction
      intro hn
      have sub : support ⊆ [v] := by
        intro u hu
        exact List.mem_singleton.mpr (Classical.byContradiction (fun h => hn ⟨u,hu,h⟩))
      have h := (List.filter_sublist.nodup nd : support.Nodup).length_le_of_subset sub
      change support.length ≤ 1 at h
      exact small h
    have pos := positive v hmem other
    have upper := bound v
    exact ⟨hmem,by omega⟩
  · exact fun _ h => h
  · exact fun v h => Nat.le_trans (bound v) (hd v (List.mem_filter.mp h).1)

end PairGraph

section Matrix
private def neighbors {V : Type} [DecidableEq V] (es : List (V × V)) (v : V) :=
  es.flatMap fun e => (if v=e.1 then [e.2] else []) ++
    (if v=e.2 then [e.1] else [])

private theorem neighbors_length {V : Type} [DecidableEq V] (es : List (V × V)) (v : V) :
    (neighbors es v).length = degree es v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [neighbors,List.flatMap_cons,List.length_append,degree,sumList_cons] at ih ⊢
    rw [ih]
    have len (P : Prop) [Decidable P] (u : V) :
        (if P then [u] else []).length = if P then 1 else 0 := by
      split <;> rfl
    simp only [len]

private theorem mem_neighbors {V : Type} [DecidableEq V] (es : List (V × V)) (v u : V)
    (he : (v,u) ∈ es ∨ (u,v) ∈ es) : u ∈ neighbors es v := by
  apply List.mem_flatMap.mpr
  rcases he with h | h
  · exact ⟨(v,u),h,List.mem_append_left _ (by simp)⟩
  · exact ⟨(u,v),h,List.mem_append_right _ (by simp)⟩

private theorem countAt_filter {V : Type} [DecidableEq V] (vs : List V)
    (nd : vs.Nodup) (p : V → Bool) (v : V) :
    countAt v (vs.filter p) = if v ∈ vs ∧ p v=true then 1 else 0 := by
  induction vs with
  | nil => simp [countAt]
  | cons a vs ih =>
    have nth := ih (List.nodup_cons.mp nd).2
    by_cases h : v=a
    · subst a
      have no := (List.nodup_cons.mp nd).1
      cases hp : p v <;> simp [hp,no,countAt,sumList_cons] at nth ⊢ <;> omega
    · cases hp : p a <;> simp [hp,h,List.filter,countAt,sumList_cons] at nth ⊢ <;>
        simpa [Ne.symm h] using nth

private theorem parityOn_eq {V : Type} (xs : List V) (f : V → Bool) :
    parityOn f xs=parity xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parityOn,parity_cons,ih]
    cases f a <;> cases parity xs f <;> rfl

private theorem sum_indicator {V : Type} (vs : List V) (p : V → Bool) :
    sumList (fun v => if p v then 1 else 0) vs = (vs.filter p).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases h : p v <;> simp [h,sumList_cons,ih,Nat.add_comm]

private theorem matrix_support_budget (M : Matrix 33 33) (X : Matrix 32 33)
    (inv : QuadForm)
    (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (es : List (Fin 33 × Fin 33))
    (hedge : ∀ i j, M i j=true → (i,j)∈es ∨ (j,i)∈es)
    (failed : List (Fin 33)) (nd : failed.Nodup)
    (hf : ∀ i∈failed, degree es i=1 ∧ w i=true)
    (d : Fin 33 → Nat) (hd : ∀ i, degree es i ≤ d i) :
    failed.length ≤ 2 + sumList (fun i => d i-2) ((finList 33).filter w) := by
  let vs := finList 33
  let rows := fun j => vs.filter (fun i => M i j)
  have hv : vs.Nodup := by decide
  have eq (z : Cube 33) (j : Fin 33) : parityOn z (rows j)= act (transpose M) z j := by
    rw [parityOn_filter,parityOn_eq]
    rfl
  have bound (v : Fin 33) : sumList (fun j => countAt v (rows j)) vs ≤ degree es v := by
    have hc (j : Fin 33) : countAt v (rows j) = if M v j then 1 else 0 := by
      simpa [rows,vs,mem_finList] using countAt_filter vs hv (fun i => M i j) v
    simp only [hc,sum_indicator]
    rw [← neighbors_length]
    exact (List.filter_sublist.nodup hv).length_le_of_subset
      (fun j hj => mem_neighbors es v j (hedge _ _ (List.mem_filter.mp hj).2))
  refine paired_support_budget vs hv rows w pivot hw
    (fun j _ => (eq w j).trans (congrFun hz j)) ?_ ?_ failed nd d ?_ ?_
  · intro z h hp
    have hz' : act (transpose M) z=fun _ => false :=
      funext fun j => (eq z j).symm.trans (h j (mem_finList j))
    funext j
    simpa [hp] using NullConfinement.null_unique M X inv w pivot hw hz right z hz' j
  · exact fun _ _ _ hi => (List.mem_filter.mp hi).1
  · intro v hm
    exact ⟨mem_finList _,(hf v hm).2,(hf v hm).1 ▸ bound v⟩
  · exact fun v _ => Nat.le_trans (bound v) (hd v)

end Matrix

private theorem physical_support_at_length {n : Nat} (len : n=33) (f : F) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n)
    (hs : ∀ i j, M i j=M j i) (diag : ∀ i, M i i=false)
    (hfactor : mul X (mul M (transpose X))=omegaMat4 (f16Mat f))
    (es : List (Fin n × Fin n))
    (hedge : ∀ i j, M i j=true → (i,j)∈es ∨ (j,i)∈es)
    (failed : List (Fin n)) (nd : failed.Nodup)
    (leaf : ∀ i∈failed, degree es i=1 ∧ ∃ j, (∀ k, M i k = (j==k)) ∧
      pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i))=false)
    (d : Fin n → Nat) (hd : ∀ i, degree es i ≤ d i) :
    ∃ (w : Cube n) (pivot : Fin n), w pivot=true ∧ act (transpose M) w=(fun _ => false) ∧
      failed.length ≤ 2 + sumList (fun i => d i-2) ((finList n).filter w) := by
  subst n
  have right (v) : act X (act M (act (transpose X) (applyForm (invForm f) v)))=v := by
    rw [act_mul M (transpose X),act_mul X,hfactor]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v)=v
    rw [← form_eq]
    exact apply_inverse f hf v
  obtain ⟨w,pivot,hw,hz,_⟩ := NullConfinement.one_null M X (invForm f) hs diag right
  refine ⟨w,pivot,hw,hz,matrix_support_budget M X (invForm f) w pivot hw hz right es hedge failed nd ?_ d hd⟩
  intro i hi
  obtain ⟨hdegree,j,hrow,hmiss⟩ := leaf i hi
  refine ⟨hdegree,?_⟩
  cases bit : w i with
  | true => rfl
  | false =>
    have h := leaf_of_zero_kernel_bit M X (invForm f) w pivot i j hw hz right hrow bit
    rw [hmiss] at h
    contradiction

variable [DecidableEq LinVec]

/-- A near character pays branch excess only at the directions with a nonzero
coordinate of its left-null vector. The degree is counted on raw product occurrences. -/
theorem physical_support_budget (ks : List LinVec) (len : ks.length=33) (f : F) (hf : 0<f.val)
    (rs : List Row) (he : selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (failed : List (Fin ks.length)) (nd : failed.Nodup) (miss : ∀ i∈failed, MissedLeaf ks f rs i) :
    ∃ (w : Cube ks.length) (pivot : Fin ks.length), w pivot=true ∧
      act (transpose (adjacency ks f rs)) w=(fun _ => false) ∧
      failed.length ≤ 2 + sumList (fun i => selectedDegree ks f rs i-2) ((finList ks.length).filter w) := by
  refine physical_support_at_length len f hf (adjacency ks f rs) (directions ks)
    (symmetric ks f rs) (diagonal_zero ks f rs) ((factorization rs f ks cover).trans he)
    (rawEdges ks f rs) (raw_edge_support ks f rs cover) failed nd ?_ _
    (fun i => Nat.le_of_eq (raw_degree_exact ks f rs i cover))
  intro i hi
  obtain ⟨pre,r,post,x,y,hx,rfl,rfl,hne,lit,ori,alone,hm⟩ := miss i hi
  have hmem : r∈pre++r::post := List.mem_append_right _ (List.Mem.head _)
  obtain ⟨hu,hv⟩ := cover r hmem lit
  have hy : y∈ks := by rcases ori with ⟨_,e⟩ | ⟨e,_⟩; exact e ▸ hv; exact e ▸ hu
  refine ⟨(raw_degree_exact _ _ _ _ cover).trans (leaf_degree_one _ _ _ _ _ _ _ hx hne lit ori alone),
    index ks y hy,physical_leaf_row _ _ _ _ _ _ _ hx hy hne lit ori alone,?_⟩
  rw [direction_index,direction_index,hm]


/-- The physical direction is active and lies on a left-null vector at its own coordinate. -/
def OnSupport (ks : List LinVec) (rs : List Row) (f : F) (x : LinVec) : Prop :=
  ∃ hx : x ∈ active rs f ks, ∃ w : Cube (active rs f ks).length,
    act (transpose (adjacency (active rs f ks) f rs)) w = (fun _ => false) ∧
    w (index (active rs f ks) x hx)=true

noncomputable def supportChars (ks : List LinVec) (rs : List Row) (x : LinVec) : List F :=
  open Classical in
  (near (fun f => (active rs f ks).length)).filter (fun f => decide (OnSupport ks rs f x))

def localDegree (rs : List Row) (x : LinVec) (f : F) :=
  ((tags rs x).filter (charBit f)).length

omit [DecidableEq LinVec] in
private theorem sum_map {V K : Type} (xs : List V) (g : V → K) (w : K → Nat) :
    sumList w (xs.map g) = sumList (fun x => w (g x)) xs := by
  induction xs <;> simp [*]

omit [DecidableEq LinVec] in
private theorem sum_get {V : Type} (xs : List V) (w : V → Nat) :
    sumList (fun i => w (xs.get i)) (finList xs.length)=sumList w xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons,finList,sumList_cons,sum_map]
    exact congrArg (w v + ·) ih

omit [DecidableEq LinVec] in
private theorem sum_filter_ite {V : Type} (xs : List V) (keep : V → Bool) (w : V → Nat) :
    sumList w (xs.filter keep) = sumList (fun x => if keep x then w x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : keep a <;> simp [h,ih]

/-- Sum over the near characters using the same cover and the same physical tags. -/
theorem summed_support_budget (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup)
    (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let fs := near (fun f => (active rs f ks).length)
    sumList (fun f => (failed f).length) fs ≤
      2*fs.length + sumList (fun x => sumList (fun f => localDegree rs x f-2)
        (supportChars ks rs x)) ks := by
  classical
  let fs := near (fun f => (active rs f ks).length)
  let charge := fun f x => if OnSupport ks rs f x then localDegree rs x f-2 else 0
  have per (f : F) (hmem : f ∈ fs) : (failed f).length ≤ 2+sumList (charge f) ks := by
    let as := active rs f ks
    have at33 : as.length=33 := of_decide_eq_true (List.mem_filter.mp hmem).2
    have listEq : as=ks.filter (fun k => (tags rs k).any (charBit f)) := active_filter ks _ nd f
    have andup : as.Nodup := listEq ▸ List.filter_sublist.nodup nd
    have pos : 0<f.val := by
      by_cases z : f=0
      · subst f
        have off : ∀ t : F, charBit 0 t=false := by decide
        have empty : as=[] := by
          rw [listEq]
          apply List.filter_eq_nil_iff.mpr
          intro x _
          simp [off]
        rw [empty] at at33
        contradiction
      · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    obtain ⟨w,pivot,hw,hz,budget⟩ := physical_support_budget as at33 f pos rs (he f)
      (active_cover rs f ks cover) (failed f) (ndf f) (miss f)
    have bounds := sumList_le
      (fun i => if w i then selectedDegree as f rs i-2 else 0)
      (fun i => charge f (as.get i)) (finList as.length) (by
        intro i _
        by_cases h : w i=true
        · have hget : as.get i∈as := List.get_mem _ _
          have hidx : index as (as.get i) hget=i := Fin.ext (andup.idxOf_getElem i i.isLt)
          have hstar := selected_star as rs f (as.get i) hget
          rw [hidx] at hstar
          have hon : OnSupport ks rs f (as.get i) := ⟨hget,w,hz,hidx.symm ▸ h⟩
          simp only [h,ite_true,charge,ite_eq_left hon,hstar,localDegree,Nat.le_refl]
        · simp [Bool.eq_false_iff.mpr h])
    rw [← sum_filter_ite, sum_get] at bounds
    have expand : sumList (charge f) as ≤ sumList (charge f) ks := by
      rw [listEq,sum_filter_ite]
      apply sumList_le
      intro x _
      split <;> omega
    exact Nat.le_trans budget (Nat.add_le_add_left (Nat.le_trans bounds expand) _)
  have total := sumList_le _ _ fs (fun f hf => per f hf)
  rw [sumList_add,sumList_const,swap fs ks charge] at total
  have h (x : LinVec) : sumList (fun f => charge f x) fs =
      sumList (fun f => localDegree rs x f-2) (supportChars ks rs x) := by
    unfold supportChars
    rw [sum_filter_ite]
    simp only [decide_eq_true_eq,charge]
    rfl
  simpa only [h] using total

/-- A full-rank degree-four direction can spend the second branch unit on at most
one of its supporting near characters. -/
theorem four_support_cap (ks : List LinVec) (rs : List Row) (x : LinVec)
    (four : (tags rs x).length=4)
    (rank : ∀ f : F, 0<f.val → (tags rs x).any (charBit f)=true) :
    let fs := supportChars ks rs x
    sumList (fun f => localDegree rs x f-2) fs ≤
      min (2*fs.length) (fs.length+1) := by
  let fs := supportChars ks rs x
  have nd : fs.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (by decide))
  refine Nat.le_min.mpr ⟨?_,LocalBranch.four_sum _ _ four nd rank⟩
  have h := sumList_le (fun f => localDegree rs x f-2) (fun _ => 2) fs (by
    intro f _
    have le := List.length_filter_le (charBit f) (tags rs x)
    rw [four] at le
    unfold localDegree
    omega)
  simpa only [sumList_const] using h

/-- The support refinement and star cap apply to one common tagging of the
actual product trace of every valid locked program. -/
theorem program_support_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row,
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), ks.Nodup → (∀ r∈rs, r.u∈ks ∧ r.v∈ks) →
      (∀ (failed : (f : F) → List (Fin (active rs f ks).length)),
        (∀ f, (failed f).Nodup) →
        (∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) →
        let fs := near (fun f => (active rs f ks).length)
        sumList (fun f => (failed f).length) fs ≤
          2*fs.length + sumList (fun x => sumList (fun f => localDegree rs x f-2)
            (supportChars ks rs x)) ks) ∧
      (∀ x, (tags rs x).length=4 →
        (∀ f : F, 0<f.val → (tags rs x).any (charBit f)=true) →
        let fs := supportChars ks rs x
        sumList (fun f => localDegree rs x f-2) fs ≤ min (2*fs.length) (fs.length+1)) := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks nd cover =>
    ⟨summed_support_budget ks rs nd he cover,four_support_cap ks rs⟩⟩


omit [DecidableEq LinVec] in
private theorem parity_single {V : Type} [DecidableEq V] (xs : List V) (nd : xs.Nodup)
    (v : V) (w : V → Bool) :
    parity xs (fun i => (v==i) && w i) = (decide (v∈xs) && w v) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [parity_cons,ih (List.nodup_cons.mp nd).2]
    by_cases h : v=a
    · subst a
      simp [(List.nodup_cons.mp nd).1,bxor_false]
    · simp [beq_eq_false_iff_ne.mpr h,h,false_bxor]

omit [DecidableEq LinVec] in
private theorem leaf_neighbor_zero {n : Nat} (len : n=33) (M : Matrix n n)
    (sym : ∀ i j, M i j=M j i) (w : Cube n) (hz : act (transpose M) w=(fun _ => false))
    (leaf neighbor : Fin n) (row : ∀ i, M leaf i=(neighbor==i)) :
    w neighbor=false := by
  subst n
  have h := congrFun hz leaf
  change parity (finList 33) (fun i => M i leaf && w i)=false at h
  have eq : parity (finList 33) (fun i => M i leaf && w i) =
      parity (finList 33) (fun i => (neighbor==i) && w i) := by
    apply parity_congr
    intro i _
    rw [sym i leaf,row]
  rw [eq,parity_single _ (by decide)] at h
  simpa [mem_finList] using h

/-- A selected physical leaf blocks its neighbor from the kernel support,
even if the leaf's inverse pairing happens to be satisfied. -/
theorem selected_leaf_blocks (ks : List LinVec) (f : F) (pre : List Row) (r : Row)
    (post : List Row) (x y : LinVec) (hne : y≠x)
    (lit : charBit f r.tag=true)
    (ori : (r.u=y ∧ r.v=x) ∨ (r.u=x ∧ r.v=y))
    (alone : ∀ s∈pre++post, charBit f s.tag=true → s.u≠y ∧ s.v≠y)
    (cover : ∀ s∈pre++r::post, s.u∈ks ∧ s.v∈ks)
    (len : (active (pre++r::post) f ks).length=33) :
    ¬ OnSupport ks (pre++r::post) f x := by
  rintro ⟨hx,w,hz,hw⟩
  let rs := pre++r::post
  let as := active rs f ks
  obtain ⟨hu,hv⟩ := active_cover rs f ks cover r (List.mem_append_right _ (.head _)) lit
  have hy : y∈as := by rcases ori with ⟨e,_⟩ | ⟨_,e⟩; exact e ▸ hu; exact e ▸ hv
  have row := physical_leaf_row as f pre r post y x hy hx hne lit ori alone
  have zero := leaf_neighbor_zero len (adjacency as f rs) (symmetric as f rs) w hz
    (index as y hy) (index as x hx) row
  rw [hw] at zero
  contradiction

omit [DecidableEq LinVec] in
private theorem local_code_injective (ts : List F)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true)
    (a b : F) (equal : ∀ t∈ts, charBit a t=charBit b t) : a=b := by
  let c := LocalBranch.plus a b
  have table : (finList 16).all (fun a => (finList 16).all (fun b =>
      decide ((LocalBranch.plus a b).val=0 ↔ a=b) &&
      (finList 16).all (fun t => decide (charBit (LocalBranch.plus a b) t =
        bxor (charBit a t) (charBit b t)))))=true := by
    set_option maxRecDepth 16384 in
    set_option maxHeartbeats 3000000 in decide
  have props := forall_fin_of_all _ (forall_fin_of_all _ table a) b
  simp only [Bool.and_eq_true_iff] at props
  by_cases h : c.val=0
  · exact (of_decide_eq_true props.1).mp h
  · obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp (rank c (Nat.pos_of_ne_zero h))
    have xor := of_decide_eq_true (forall_fin_of_all _ props.2 t)
    change charBit c t=_ at xor
    rw [equal t ht,bxor_self] at xor
    rw [hit] at xor
    contradiction

omit [DecidableEq LinVec] in
private theorem one_disabled (ts fs : List F) (tag : F) (mem : tag ∈ ts)
    (four : ts.length=4) (nd : fs.Nodup)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true)
    (off : ∀ f∈fs, charBit f tag=false) :
    sumList (fun f => (ts.filter (charBit f)).length-2) fs ≤ 1 := by
  let others := ts.erase tag
  have perm : ts.Perm (tag::others) := List.perm_cons_erase mem
  have three : others.length=3 := by
    have e := perm.length_eq
    simp only [List.length_cons,four] at e
    omega
  have sel (f : F) (hf : f∈fs) :
      (ts.filter (charBit f)).length=(others.filter (charBit f)).length := by
    simpa [off f hf] using (perm.filter (charBit f)).length_eq
  have same (f g : F) (hf : f∈fs) (hg : g∈fs)
      (h₁ : (ts.filter (charBit f)).length=3)
      (h₂ : (ts.filter (charBit g)).length=3) : f=g := by
    have a := List.length_filter_eq_length_iff.mp ((sel f hf).symm.trans (h₁.trans three.symm))
    have b := List.length_filter_eq_length_iff.mp ((sel g hg).symm.trans (h₂.trans three.symm))
    apply local_code_injective ts rank f g
    intro t ht
    rcases List.mem_cons.mp (perm.mem_iff.mp ht) with rfl | ht
    · rw [off f hf,off g hg]
    · rw [a t ht,b t ht]
  let active := fs.filter (fun f => decide ((ts.filter (charBit f)).length=3))
  have bound (f : F) (hf : f∈fs) : (ts.filter (charBit f)).length ≤ 3 := by
    rw [sel f hf,← three]
    exact List.length_filter_le _ _
  have sum := sumList_le (fun f => (ts.filter (charBit f)).length-2)
    (fun f => if (ts.filter (charBit f)).length=3 then 1 else 0) fs (by
      intro f hf
      have cap := bound f hf
      split <;> omega)
  have count : sumList (fun f => if (ts.filter (charBit f)).length=3 then 1 else 0) fs =
      active.length := by
    simpa only [decide_eq_true_eq] using
      sum_indicator fs (fun f => decide ((ts.filter (charBit f)).length=3))
  rw [count] at sum
  apply Nat.le_trans sum
  by_cases any : ∃ f, f∈active
  · obtain ⟨f,hf⟩ := any
    have nd' : active.Nodup := List.filter_sublist.nodup nd
    have sub : active ⊆ [f] := by
      intro g hg
      have a := List.mem_filter.mp hg
      have b := List.mem_filter.mp hf
      exact List.mem_singleton.mpr (same g f a.1 b.1
        (of_decide_eq_true a.2) (of_decide_eq_true b.2))
    exact nd'.length_le_of_subset sub
  · cases h : active with
    | nil => decide
    | cons a xs => exact False.elim (any ⟨a,by simp [h]⟩)

/-- In a full-rank four-star, one permanently degree-one neighbor reduces the
entire supporting near-character charge to one. Its incident tag must be off
on the support, leaving only the pattern with all other tags on. -/
theorem four_with_leaf_cap (ks : List LinVec) (pre : List Row) (r : Row)
    (post : List Row) (x y : LinVec) (hne : y≠x)
    (ori : (r.u=y ∧ r.v=x) ∨ (r.u=x ∧ r.v=y))
    (alone : ∀ s∈pre++post, s.u≠y ∧ s.v≠y)
    (cover : ∀ s∈pre++r::post, s.u∈ks ∧ s.v∈ks)
    (four : (tags (pre++r::post) x).length=4)
    (rank : ∀ f : F, 0<f.val → (tags (pre++r::post) x).any (charBit f)=true) :
    let rs := pre++r::post
    sumList (fun f => localDegree rs x f-2) (supportChars ks rs x) ≤ 1 := by
  let rs := pre++r::post
  have hr : r∈rs := List.mem_append_right _ (.head _)
  have occ : (x,r.tag) ∈ occurrences rs := by
    rcases ori with ⟨_,h⟩ | ⟨h,_⟩
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,by simp [h]⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,by simp [h]⟩)
  have tag_mem : r.tag ∈ tags rs x :=
    List.mem_map.mpr ⟨(x,r.tag),List.mem_filter.mpr ⟨occ,by simp⟩,rfl⟩
  refine one_disabled (tags rs x) (supportChars ks rs x) r.tag tag_mem four
    (List.filter_sublist.nodup (List.filter_sublist.nodup (by decide))) rank ?_
  intro f hf
  classical
  have mem : f∈near (fun g => (active rs g ks).length) ∧
      decide (OnSupport ks rs f x)=true := List.mem_filter.mp hf
  have len : (active rs f ks).length=33 :=
    of_decide_eq_true (List.mem_filter.mp mem.1).2
  cases h : charBit f r.tag with
  | false => rfl
  | true =>
    exact False.elim (selected_leaf_blocks ks f pre r post x y hne h ori
      (fun s hs _ => alone s hs) cover len (of_decide_eq_true mem.2))


/-- There are four possible triple selectors and one all-four selector.
The six-unit absolute cap holds for every supporting subset. -/
theorem four_support_six (ks : List LinVec) (rs : List Row) (x : LinVec)
    (four : (tags rs x).length=4)
    (rank : ∀ f : F, 0<f.val → (tags rs x).any (charBit f)=true) :
    sumList (fun f => localDegree rs x f-2) (supportChars ks rs x) ≤ 6 := by
  let ts := tags rs x
  let fs := supportChars ks rs x
  let code := fun f : F => ts.map (charBit f)
  have inj (a b : F) (eq : code a=code b) : a=b := by
    apply local_code_injective ts rank
    intro t ht
    have same (xs : List F) (e : xs.map (charBit a) = xs.map (charBit b))
        (t : F) (ht : t∈xs) : charBit a t=charBit b t := by
      induction xs with
      | nil => cases ht
      | cons s xs ih =>
        have both := List.cons.inj e
        rcases List.mem_cons.mp ht with rfl | h
        · exact both.1
        · exact ih both.2 h
    exact same ts eq t ht
  let high := fs.filter (fun f => decide (3 ≤ localDegree rs x f))
  have nd : (high.map code).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.filter_sublist.nodup (List.filter_sublist.nodup
      (List.filter_sublist.nodup (by decide)))).imp (fun ne eq => ne (inj _ _ eq))
  let words : List (List Bool) :=
    [[false,true,true,true],[true,false,true,true],[true,true,false,true],
      [true,true,true,false],[true,true,true,true]]
  have sub : high.map code ⊆ words := by
    intro w hw
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
    have hlen : (code f).length=4 := by simpa [code,ts] using four
    have deg : ((code f).filter id).length=localDegree rs x f := by
      have aux (xs : List F) :
          ((xs.map (charBit f)).filter id).length=(xs.filter (charBit f)).length := by
        induction xs with
        | nil => rfl
        | cons a xs ih => cases h : charBit f a <;> simp [h,ih]
      exact aux ts
    have big := of_decide_eq_true (List.mem_filter.mp hf).2
    rw [← deg] at big
    generalize code f = w at hlen big ⊢
    match w with
    | [a,b,c,d] =>
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [words]
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hlen
  have hsize := nd.length_le_of_subset sub
  change (high.map code).length ≤ 5 at hsize
  rw [List.length_map] at hsize
  let full := fs.filter (fun f => decide (localDegree rs x f=4))
  have full_size : full.length ≤ 1 := by
    have unique (a b : F) (ha : a∈full) (hb : b∈full) : a=b := by
      apply LocalBranch.unique_full ts rank
      · exact List.length_filter_eq_length_iff.mp ((of_decide_eq_true (List.mem_filter.mp ha).2 :
          localDegree rs x a=4).trans four.symm)
      · exact List.length_filter_eq_length_iff.mp ((of_decide_eq_true (List.mem_filter.mp hb).2 :
          localDegree rs x b=4).trans four.symm)
    cases eq : full with
    | nil => decide
    | cons a xs =>
      have ndFull : full.Nodup := List.filter_sublist.nodup
        (List.filter_sublist.nodup (List.filter_sublist.nodup (by decide)))
      have h := ndFull.length_le_of_subset (l₂ := [a]) (fun b hb =>
        List.mem_singleton.mpr (unique b a hb (by simp [eq])))
      simpa only [eq,List.length_singleton] using h
  have bill := sumList_le (fun f => localDegree rs x f-2)
    (fun f => (if 3 ≤ localDegree rs x f then 1 else 0) +
      (if localDegree rs x f=4 then 1 else 0)) fs (by
        intro f _
        have h : localDegree rs x f ≤ 4 := four ▸ List.length_filter_le (charBit f) ts
        split <;> split <;> omega)
  rw [sumList_add] at bill
  have e1 : sumList (fun f => if 3 ≤ localDegree rs x f then 1 else 0) fs = high.length := by
    simpa only [decide_eq_true_eq] using sum_indicator fs (fun f => decide (3 ≤ localDegree rs x f))
  have e2 : sumList (fun f => if localDegree rs x f=4 then 1 else 0) fs = full.length := by
    simpa only [decide_eq_true_eq] using sum_indicator fs (fun f => decide (localDegree rs x f=4))
  rw [e1,e2] at bill
  exact Nat.le_trans bill (Nat.add_le_add hsize full_size)

end Matmul4x4.Proofs.KernelSupportBranch
