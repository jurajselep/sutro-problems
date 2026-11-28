import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.SharedImageLeaf
import Matmul4x4.Proofs.TaggedAdjacency

section
namespace Matmul4x4.Proofs.ConnectedLeafBudget
open Pigeonhole
variable {V : Type} [DecidableEq V]

def Crosses (us : List V) (e : V × V) : Prop :=
  (e.1 ∈ us ∧ e.2 ∉ us) ∨ (e.2 ∈ us ∧ e.1 ∉ us)

/-- Each nontrivial cut of the listed vertices has an edge. Edges can repeat. -/
def Connected (vs : List V) (es : List (V × V)) : Prop :=
  ∀ us : List V, (∃ v ∈ vs, v ∈ us) → (∃ v ∈ vs, v ∉ us) → ∃ e ∈ es, Crosses us e

/-- Reachability treats each physical edge as undirected. -/
inductive Reach (es : List (V × V)) (v : V) : V → Prop where
  | here : Reach es v v
  | step {a b : V} : Reach es v a → ((a,b) ∈ es ∨ (b,a) ∈ es) → Reach es v b

omit [DecidableEq V] in
private theorem reach_cut (es : List (V × V)) (us : List V) (v b : V)
    (hv : v ∈ us) (hr : Reach es v b) : b ∈ us ∨ ∃ e ∈ es, Crosses us e := by
  induction hr with
  | here => exact Or.inl hv
  | @step a b _ he ih =>
    rcases ih with ha | hcut
    · by_cases hb : b ∈ us
      · exact Or.inl hb
      · rcases he with hf | hf
        · exact Or.inr ⟨(a,b),hf,Or.inl ⟨ha,hb⟩⟩
        · exact Or.inr ⟨(b,a),hf,Or.inr ⟨ha,hb⟩⟩
    · exact Or.inr hcut

omit [DecidableEq V] in
theorem connected_of_reach (vs : List V) (es : List (V × V))
    (hr : ∀ a ∈ vs, ∀ b ∈ vs, Reach es a b) : Connected vs es := by
  rintro us ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  exact (reach_cut es us a b ha' (hr a ha b hb)).resolve_left hb'

/-- Binary adjacency may be supplied as neighbor lists, retaining repetitions. -/
def parityOn (z : V → Bool) : List V → Bool
  | [] => false
  | v::vs => z v ^^ parityOn z vs

omit [DecidableEq V] in
private theorem parity_congr (vs : List V) (y z : V → Bool)
    (h : ∀ v ∈ vs, y v = z v) : parityOn y vs = parityOn z vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [parityOn, h v (.head _), ih (fun a ha => h a (.tail _ ha))]

omit [DecidableEq V] in
private theorem parity_zero (vs : List V) : parityOn (fun _ => false) vs = false := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [parityOn, ih]

omit [DecidableEq V] in
/-- The unique binary kernel vector with a 1 at the root has its whole
support in the root's component. The neighbor lists define adjacency and
can include parallel occurrences or either orientation of an edge. -/
theorem root_reaches_support (es : List (V × V)) (neighbors : V → List V)
    (hedge : ∀ a, ∀ b ∈ neighbors a, (a,b) ∈ es ∨ (b,a) ∈ es)
    (root : V) (z : V → Bool) (hroot : z root = true)
    (hz : ∀ a, parityOn z (neighbors a) = false)
    (huniq : ∀ y : V → Bool, (∀ a, parityOn y (neighbors a) = false) → y root = true → y = z)
    (b : V) (hb : z b = true) : Reach es root b := by
  classical
  let y := fun a => if Reach es root a then z a else false
  have hstable (a v : V) (hv : v ∈ neighbors a) : Reach es root a ↔ Reach es root v := by
    have adj := hedge a v hv
    exact ⟨fun h => h.step adj, fun h => h.step adj.symm⟩
  have hy (a : V) : parityOn y (neighbors a) = false := by
    by_cases hr : Reach es root a
    · rw [parity_congr _ y z (fun v hv => ite_eq_left ((hstable a v hv).mp hr))]
      exact hz a
    · rw [parity_congr _ y (fun _ => false)
        (fun v hv => ite_eq_right (fun h => hr ((hstable a v hv).mpr h)))]
      exact parity_zero _
  have eq : y = z := huniq y hy (by simp [y, Reach.here, hroot])
  apply Classical.byContradiction
  intro hn
  have q := congrFun eq b
  simp [y, hn, hb] at q

def degree (es : List (V × V)) (v : V) : Nat :=
  sumList (fun e => (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)) es

private theorem grow (vs : List V) (nd : vs.Nodup) (us : List V) (todo : List (V × V))
    (cross : ∀ ts : List V, us ⊆ ts → (∃ v ∈ vs, v ∉ ts) → ∃ e ∈ todo, Crosses ts e) :
    vs.length ≤ us.length + todo.length := by
  classical
  by_cases missing : ∃ v ∈ vs, v ∉ us
  · obtain ⟨e, he, hu⟩ := cross us (fun _ h => h) missing
    have expand (v : V) (ends : e.1 ∈ v::us ∧ e.2 ∈ v::us) :
        vs.length ≤ us.length + todo.length := by
      have lt := List.length_erase_of_mem he
      have next := grow vs nd (v::us) (todo.erase e) (by
        intro ts hx hm
        have old : us ⊆ ts := fun x h => hx (List.Mem.tail v h)
        obtain ⟨f,hf,hfcut⟩ := cross ts old hm
        have ne : f ≠ e := by
          rintro rfl
          rcases hfcut with ⟨_,ha⟩ | ⟨_,ha⟩
          · exact ha (hx ends.2)
          · exact ha (hx ends.1)
        exact ⟨f,(List.mem_erase_of_ne ne).2 hf,hfcut⟩)
      simp only [List.length_cons] at next
      have hp : 0 < todo.length := List.length_pos_of_mem he
      omega
    rcases hu with ⟨ha,_⟩ | ⟨ha,_⟩
    · exact expand e.2 ⟨.tail _ ha,.head _⟩
    · exact expand e.1 ⟨.head _,.tail _ ha⟩
  · have hsub : vs ⊆ us := by
      intro v hv
      exact Classical.byContradiction fun hn => missing ⟨v,hv,hn⟩
    have bound := nd.length_le_of_subset hsub
    omega
termination_by todo.length
decreasing_by
  rw [List.length_erase_of_mem he]
  have hp := List.length_pos_of_mem he
  omega

/-- A connected edge list on distinct vertices contains at least n−1 physical edges. -/
theorem edge_floor (vs : List V) (es : List (V × V)) (nd : vs.Nodup)
    (hc : Connected vs es) : vs.length ≤ es.length + 1 := by
  cases vs with
  | nil => simp
  | cons v vs =>
    have h := grow (v::vs) nd [v] es (fun ts hsub hm =>
      hc ts ⟨v,.head _,hsub (.head _)⟩ hm)
    simpa only [List.length_singleton, Nat.add_comm 1] using h

private theorem oneSum (vs : List V) (v : V) :
    sumList (fun u => if u = v then 1 else 0) vs = vs.count v := by
  induction vs with
  | nil => rfl
  | cons u xs ih => by_cases he : u=v <;> simp [he, ih, Nat.add_comm]

private theorem handshake (vs : List V) (es : List (V × V)) (nd : vs.Nodup)
    (hend : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) : sumList (degree es) vs = 2*es.length := by
  induction es with
  | nil =>
    change sumList (fun _ => 0) vs = _
    simp [sumList_const]
  | cons e es ih =>
    have hg : degree (e::es) = fun v => ((if v=e.1 then 1 else 0) + (if v=e.2 then 1 else 0)) + degree es v := rfl
    obtain ⟨h1,h2⟩ := hend e (.head _)
    rw [hg, sumList_add, sumList_add, oneSum, oneSum, List.nodup_iff_count_of_mem.mp nd _ h1,
      List.nodup_iff_count_of_mem.mp nd _ h2, ih (fun f hf => hend f (.tail _ hf))]
    simp; omega

omit [DecidableEq V] in
private theorem leaf_balance (vs : List V) (d : V → Nat) :
    (vs.filter (fun v => d v == 1)).length + sumList d vs ≤
    2*vs.length + sumList (fun v => d v-2) vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    by_cases h : d v = 1 <;> simp [h] <;> omega

/-- In any finite connected undirected multigraph, leaves number at most two
plus the sum of degrees in excess of two. A loop counts twice at its endpoint. -/
theorem leaves_le_branching (vs : List V) (es : List (V × V)) (nd : vs.Nodup)
    (hend : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) (hc : Connected vs es) :
    (vs.filter (fun v => degree es v == 1)).length ≤ 2+sumList (fun v => degree es v-2) vs := by
  have n := edge_floor vs es nd hc
  have h := handshake vs es nd hend
  have B := leaf_balance vs (degree es)
  omega

private theorem sum_erase {xs : List V} (w : V → Nat) {v : V} (hv : v ∈ xs) :
    w v + sumList w (xs.erase v) = sumList w xs := by
  induction xs with
  | nil => cases hv
  | cons a xs ih =>
    by_cases he : a=v
    · subst a; simp
    · have ht : v ∈ xs := (List.mem_cons.mp hv).resolve_left (Ne.symm he)
      have h := ih ht
      rw [List.erase_cons_tail (by simpa using he : ¬(a == v) = true)]
      simp only [sumList_cons]
      omega

private theorem sum_subset {xs ys : List V} (nd : xs.Nodup) (sub : xs ⊆ ys) (w : V → Nat) :
    sumList w xs ≤ sumList w ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hn := List.nodup_cons.mp nd
    have hm : a ∈ ys := sub (.head _)
    have ht : xs ⊆ ys.erase a := by
      intro v hv
      have ne : v ≠ a := fun h => hn.1 (h ▸ hv)
      exact (List.mem_erase_of_ne ne).2 (sub (.tail _ hv))
    have h := ih hn.2 ht
    have eq := sum_erase w hm
    simp only [sumList_cons]
    omega

/-- A subset of leaves in one parity component is bounded by the ambient
physical branching, even when cancellations deleted edges and split components. -/
theorem component_leaf_budget (vs : List V) (es : List (V × V)) (nd : vs.Nodup)
    (hend : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) (hc : Connected vs es)
    (failed ambient : List V) (nf : failed.Nodup)
    (hf : ∀ v ∈ failed, v ∈ vs ∧ degree es v = 1)
    (sub : vs ⊆ ambient) (physical : V → Nat) (hd : ∀ v ∈ vs, degree es v ≤ physical v) :
    failed.length ≤ 2+sumList (fun v => physical v-2) ambient := by
  have hc1 := leaves_le_branching vs es nd hend hc
  have hl : failed.length ≤ (vs.filter (fun v => degree es v == 1)).length :=
    nf.length_le_of_subset (fun v h => List.mem_filter.mpr ⟨(hf v h).1, beq_iff_eq.mpr (hf v h).2⟩)
  have hm := sumList_le (fun v => degree es v-2) (fun v => physical v-2) vs
    (fun v hv => Nat.sub_le_sub_right (hd v hv) 2)
  have ht := sum_subset nd sub (fun v => physical v-2)
  omega

omit [DecidableEq V] in
private theorem Reach.join {es : List (V × V)} {a b c : V} (ha : Reach es a b)
    (hb : Reach es b c) : Reach es a c := by
  induction hb with
  | here => exact ha
  | step _ e ih => exact ih.step e

omit [DecidableEq V] in
private theorem Reach.flip {es : List (V × V)} {a b : V} (h : Reach es a b) :
    Reach es b a := by
  induction h with
  | here => exact .here
  | step _ e ih => exact (Reach.here.step e.symm).join ih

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

/-- In a binary adjacency with a one-dimensional kernel, the failed leaves
on its unique nonzero kernel vector obey the ambient physical branching bound. -/
theorem kernel_leaf_budget (ambient : List V) (es : List (V × V))
    (nd : ambient.Nodup) (ends : ∀ e ∈ es, e.1 ∈ ambient ∧ e.2 ∈ ambient)
    (neighbors : V → List V) (hedge : ∀ a, ∀ b ∈ neighbors a, (a,b) ∈ es ∨ (b,a) ∈ es)
    (root : V) (z : V → Bool) (hroot : z root = true)
    (hz : ∀ a, parityOn z (neighbors a) = false)
    (huniq : ∀ y : V → Bool, (∀ a, parityOn y (neighbors a) = false) → y root = true → y = z)
    (failed : List V) (nf : failed.Nodup)
    (hf : ∀ v ∈ failed, v ∈ ambient ∧ degree es v = 1 ∧ z v = true)
    (physical : V → Nat) (hd : ∀ v ∈ ambient, degree es v ≤ physical v) :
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
      (reach a ((vertex a).mp ha).2).flip.join (reach b ((vertex b).mp hb).2)))
    failed ambient nf
  · intro v hv
    obtain ⟨ha,h1,hb⟩ := hf v hv
    have hm := (vertex v).mpr ⟨ha,root_reaches_support es neighbors hedge root z hroot hz huniq v hb⟩
    exact ⟨hm,(deg v hm).trans h1⟩
  · exact fun v h => ((vertex v).mp h).1
  · exact fun v h => (deg v h) ▸ hd v ((vertex v).mp h).1

end Matmul4x4.Proofs.ConnectedLeafBudget
end

section
namespace Matmul4x4.Proofs.NullConfinement
open Pigeonhole Algebra CharacterIntersection InverseLeaf SharedImageLeaf

private theorem coord {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (i : α) (v : α → Bool) :
    parity xs (fun j => decide (i=j) && v j) = (decide (i∈xs) && v i) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp hn).2]
    by_cases h : i=j
    · subst j; simp [(List.nodup_cons.mp hn).1,bxor_false]
    · simp [h,false_bxor]

private theorem dot_unit (v : Cube 33) (j : Fin 33) : dot v (unit j)=v j := by
  unfold dot unit
  calc
    _ = parity (finList 33) (fun i => decide (j=i) && v i) := by
      apply parity_congr
      intro i _
      rw [Bool.beq_eq_decide_eq,Bool.and_comm]
    _ = _ := by simpa [mem_finList] using coord (finList 33) (by decide) j v

private theorem dot_xor (w u v : Cube 33) :
    dot w (fun i => bxor (u i) (v i)) = bxor (dot w u) (dot w v) := by
  unfold dot
  rw [← parity_xor]
  apply parity_congr
  intro i _
  cases w i <;> rfl

/-- Every left-null vector is determined by its value at any true coordinate of w. -/
theorem null_unique (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (z : Cube 33) (hn : act (transpose M) z=fun _ => false) :
    ∀ i, z i = (w i && z pivot) := by
  have orth (v : Cube 33) (zero : dot w v=false) : dot z v=false := by
    obtain ⟨x,hx⟩ := image_of_zero_dot M X inv w pivot hw hz right v zero
    rw [← hx,dot_act,hn]
    simp [dot]
  intro i
  cases hi : w i with
  | false => simpa only [dot_unit,Bool.false_and] using orth (unit i) (by simpa only [dot_unit] using hi)
  | true =>
    have same := orth (fun k => bxor (unit i k) (unit pivot k)) (by rw [dot_xor,dot_unit,dot_unit,hi,hw]; rfl)
    rw [dot_xor,dot_unit,dot_unit] at same
    cases hzi : z i <;> cases hzp : z pivot <;> simp_all [bxor]

/-- Restricting to a union of adjacency components preserves a left-null vector. -/
theorem restrict_null (M : Matrix 33 33) (w keep : Cube 33)
    (hz : act (transpose M) w=fun _ => false)
    (closed : ∀ i j, M i j=true → keep i=keep j) :
    act (transpose M) (fun i => w i && keep i) = fun _ => false := by
  funext j
  have row := congrFun hz j
  change parity (finList 33) (fun i => M i j && w i)=false at row
  change parity (finList 33) (fun i => M i j && (w i && keep i))=false
  calc
    _ = parity (finList 33) (fun i => (M i j && w i) && keep j) := by
      apply parity_congr
      intro i _
      cases h : M i j with
      | false => rfl
      | true => rw [closed i j h]; rfl
    _ = _ := by rw [parity_and,row]; rfl

/-- Every vertex with a true null bit belongs to every closed vertex set containing the pivot. -/
theorem confined (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w keep : Cube 33) (pivot : Fin 33) (hw : w pivot=true) (hp : keep pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (closed : ∀ i j, M i j=true → keep i=keep j) :
    ∀ i, w i=true → keep i=true := by
  intro i hi
  have h := null_unique M X inv w pivot hw hz right _ (restrict_null M w keep hz closed) i
  simpa [hi,hw,hp] using h


private theorem act_xor {n m : Nat} (A : Matrix n m) (u v : Cube m) :
    act A (fun j => bxor (u j) (v j)) = fun i => bxor (act A u i) (act A v i) := by
  funext i
  simp only [act,and_bxor_distrib_left,parity_xor]

/-- An alternating 33-vertex form with invertible 32-dimensional compression
has a nonzero null direction. Construct it from a collision of X M. -/
theorem exists_null (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (sym : transpose M=M) (alt : ∀ v, dot v (act M v)=false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v) :
    ∃ (w : Cube 33) (pivot : Fin 33), w pivot=true ∧ act (transpose M) w=fun _ => false := by
  let F := fun v => act X (act M v)
  obtain ⟨a,b,ne,collision⟩ := compression_collision F
  let w : Cube 33 := fun i => bxor (a i) (b i)
  have fw : F w=fun _ => false := by
    change act X (act M (fun j => bxor (a j) (b j)))=_
    simp only [act_xor]
    change (fun i => bxor (F a i) (F b i))=_
    rw [collision]
    simp only [bxor_self]
  have hp : ∃ pivot, w pivot=true := by
    apply Classical.byContradiction
    intro hn
    apply ne
    funext i
    have h : w i≠true := fun h => hn ⟨i,h⟩
    change bxor (a i) (b i)≠true at h
    cases ha : a i <;> cases hb : b i <;> simp_all [bxor]
  obtain ⟨pivot,hw⟩ := hp
  let S := fun y => act M (act (transpose X) (applyForm inv y))
  have orth (y) : dot w (S y)=false := by
    change dot w (act M (act (transpose X) (applyForm inv y)))=false
    rw [dot_act,sym,dot_act]
    change dot (F w) (applyForm inv y)=false
    rw [fw]
    simp [dot]
  obtain ⟨y,hy⟩ := section_covers w pivot hw S (act X) right orth (act M w) (alt w)
  have zero := (right y).symm.trans (congrArg (act X) hy)
  change y=F w at zero
  rw [fw] at zero
  refine ⟨w,pivot,hw,?_⟩
  rw [sym,← hy,zero]
  funext i
  simp [S,act,applyForm]


private theorem symmetric_sum {α : Type} (xs : List α) (f : α → α → Bool)
    (hs : ∀ i j, f i j=f j i) (hd : ∀ i, f i i=false) :
    parity xs (fun i => parity xs (f i))=false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity_cons,hd,false_bxor,parity_xor,ih,bxor_false]
    have e : parity xs (f a)=parity xs (fun i => f i a) := by
      apply parity_congr
      intro i _
      exact hs a i
    rw [e,bxor_self]

/-- Over the binary field, symmetry and zero diagonal imply alternation. -/
theorem alternating {n : Nat} (M : Matrix n n) (hs : ∀ i j, M i j=M j i)
    (hd : ∀ i, M i i=false) (v : Cube n) : dot v (act M v)=false := by
  let f := fun i j => (M i j && v j) && v i
  change parity (finList n) (fun i => v i && parity (finList n) (fun j => M i j && v j))=false
  calc
    _ = parity (finList n) (fun i => parity (finList n) (f i)) := by
      apply parity_congr
      intro i _
      rw [Bool.and_comm]
      exact (parity_and _ _ _).symm
    _ = false := by
      apply symmetric_sum
      · intro i j
        simp only [f,hs i j]
        cases M j i <;> cases v i <;> cases v j <;> rfl
      · intro i; simp [f,hd]

/-- A concrete symmetric, loop-cancelled matrix with invertible compression
has exactly one nonzero left-null vector, up to the choice of its pivot. -/
theorem one_null (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (hs : ∀ i j, M i j=M j i) (hd : ∀ i, M i i=false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v) :
    ∃ (w : Cube 33) (pivot : Fin 33), w pivot=true ∧
      (act (transpose M) w=fun _ => false) ∧
      ∀ z, (act (transpose M) z=fun _ => false) → z pivot=true → z=w := by
  obtain ⟨w,pivot,hw,hz⟩ := exists_null M X inv (funext (fun i => funext (fun j => hs j i)))
    (alternating M hs hd) right
  refine ⟨w,pivot,hw,hz,?_⟩
  intro z hn hp
  funext i
  simpa only [hp,Bool.and_true] using null_unique M X inv w pivot hw hz right z hn i

end Matmul4x4.Proofs.NullConfinement
end

section
namespace Matmul4x4.Proofs.MatrixLeafBudget
open Pigeonhole Algebra CharacterIntersection InverseLeaf SharedImageLeaf ConnectedLeafBudget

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

/-- A 33-vertex compressed character with a supplied nonzero null vector.
The matrix may have been formed by canceling parallel occurrences in es. -/
theorem budget (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (es : List (Fin 33 × Fin 33))
    (hedge : ∀ i j, M i j=true → (i,j) ∈ es ∨ (j,i) ∈ es)
    (failed : List (Fin 33)) (nd : failed.Nodup)
    (hf : ∀ i ∈ failed, degree es i=1 ∧ ∃ j, (∀ k, M i k = (j==k)) ∧
      pairing (fun k => X k j) (applyForm inv (fun k => X k i))=false)
    (d : Fin 33 → Nat) (hd : ∀ v, degree es v ≤ d v) :
    failed.length ≤ 2 + sumList (fun v => d v-2) (finList 33) := by
  let ns := fun a => (finList 33).filter (fun j => M j a)
  have acteq (z : Cube 33) (a : Fin 33) :
      parityOn z (ns a) = act (transpose M) z a := parity_filter _ _ _
  apply kernel_leaf_budget (finList 33) es (by decide)
    (fun e _ => ⟨mem_finList _,mem_finList _⟩) ns
    (fun a b h => (hedge b a (List.mem_filter.mp h).2).symm) pivot w hw
  · intro a
    rw [acteq,hz]
  · intro y hy hp
    have hny : act (transpose M) y = fun _ => false := funext fun a => (acteq y a).symm.trans (hy a)
    funext i
    simpa [hp] using NullConfinement.null_unique M X inv w pivot hw hz right y hny i
  · exact nd
  · intro i hi
    obtain ⟨hd1,j,hj,hfailed⟩ := hf i hi
    refine ⟨mem_finList _,hd1,?_⟩
    cases hb : w i with
    | true => rfl
    | false =>
      have ht := leaf_of_zero_kernel_bit M X inv w pivot i j hw hz right hj hb
      rw [hfailed] at ht
      contradiction
  · exact fun v _ => hd v

/-- Rank-32 compression of a genuine character on 33 active vertices limits the
number of failing physical leaves to the available graph branching. -/
theorem character_budget (f : Fin 16) (hf : 0<f.val)
    (M : Matrix 33 33) (X : Matrix 32 33)
    (hs : ∀ i j, M i j=M j i) (diag : ∀ i, M i i=false)
    (factorization : mul X (mul M (transpose X))=omegaMat4 (f16Mat f))
    (es : List (Fin 33 × Fin 33))
    (hedge : ∀ i j, M i j=true → (i,j) ∈ es ∨ (j,i) ∈ es)
    (failed : List (Fin 33)) (nd : failed.Nodup)
    (leaf : ∀ i ∈ failed, degree es i=1 ∧ ∃ j, (∀ k, M i k=(j==k)) ∧
      pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i))=false)
    (d : Fin 33 → Nat) (hd : ∀ v, degree es v ≤ d v) :
    failed.length ≤ 2 + sumList (fun v => d v-2) (finList 33) := by
  have right (v) : act X (act M (act (transpose X) (applyForm (invForm f) v)))=v := by
    rw [act_mul M (transpose X),act_mul X,factorization]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v)=v
    rw [← form_eq]
    exact apply_inverse f hf v
  obtain ⟨w,pivot,hw,hz,_⟩ := NullConfinement.one_null M X (invForm f) hs diag right
  exact budget M X (invForm f) w pivot hw hz right es hedge failed nd leaf d hd

end Matmul4x4.Proofs.MatrixLeafBudget
end

section
namespace Matmul4x4.Proofs.PhysicalCharacterBudget
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf SharedImageLeaf
open TaggedAdjacency ConnectedLeafBudget

private theorem budget_at_length {n : Nat} (len : n=33) (f : Fin 16) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n) (hs : ∀ i j, M i j=M j i) (diag : ∀ i, M i i=false)
    (factorization : mul X (mul M (transpose X))=omegaMat4 (f16Mat f)) (es : List (Fin n × Fin n))
    (hedge : ∀ i j, M i j=true → (i,j) ∈ es ∨ (j,i) ∈ es) (failed : List (Fin n))
    (nd : failed.Nodup) (leaf : ∀ i ∈ failed, degree es i=1 ∧ ∃ j, (∀ k, M i k=(j==k)) ∧
      pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i))=false)
    (d : Fin n → Nat) (hd : ∀ v, degree es v ≤ d v) :
    failed.length ≤ 2 + sumList (fun v => d v-2) (finList n) := by
  subst n
  exact MatrixLeafBudget.character_budget f hf M X hs diag factorization es hedge failed nd leaf d hd

variable [DecidableEq LinVec]

/-- Count both endpoint occurrences of each selected raw product, before parity cancellation. -/
def selectedDegree (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length) :=
  sumList (fun r => if charBit f r.tag then
    b2n (position ks r.u i) + b2n (position ks r.v i) else 0) rs

theorem raw_degree_exact (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks) :
    degree (rawEdges ks f rs) i = selectedDegree ks f rs i := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun s hs => cover s (List.Mem.tail _ hs))
    cases h : charBit f r.tag with
    | false => simpa [rawEdges,rawEdge,selectedDegree,sumList,h] using tail
    | true =>
      obtain ⟨hu,hv⟩ := cover r (List.Mem.head _) h
      simp only [rawEdges, List.filterMap_cons, rawEdge, h, hu, hv, and_self,
        dite_true, degree, sumList, selectedDegree, ite_true] at tail ⊢
      change ((if i=index ks r.u hu then 1 else 0) + (if i=index ks r.v hv then 1 else 0)) + _ =
        (b2n (index ks r.u hu==i) + b2n (index ks r.v hv==i)) + _
      rw [tail]
      have eq_charge (a : Fin ks.length) : (if i=a then 1 else 0) = b2n (a==i) := by
        by_cases h : i=a
        · subst a
          simp [b2n]
        · simp [b2n,h,Ne.symm h]
      simp only [eq_charge]

theorem leaf_degree_one (ks : List LinVec) (f : Fin 16) (pre : List Row) (r : Row)
    (post : List Row) (x y : LinVec) (hx : x∈ks) (hne : x≠y) (lit : charBit f r.tag=true)
    (orientation : (r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x))
    (alone : ∀ s∈pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x) :
    selectedDegree ks f (pre++r::post) (index ks x hx) = 1 := by
  let wt := fun s : Row => if charBit f s.tag then
    b2n (position ks s.u (index ks x hx)) + b2n (position ks s.v (index ks x hx)) else 0
  have off (s) (hs : s∈pre++post) : wt s=0 := by
    cases h : charBit f s.tag with
    | false => simp [wt,h]
    | true =>
      obtain ⟨hu,hv⟩ := alone s hs h
      simp [wt,h,position_index,hu,hv,b2n]
  have clear (xs : List Row) (sub : xs ⊆ pre++post) : sumList wt xs=0 := by
    have b := sumList_le wt (fun _ => 0) xs (fun s hs => by simp [off s (sub hs)])
    simpa [sumList_const] using b
  have hit : wt r=1 := by
    rcases orientation with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
      simp [wt,lit,hu,hv,position_index,Ne.symm hne,b2n]
  change sumList wt (pre++r::post) = 1
  simp [sumList_append, sumList, clear pre (fun _ hm => List.mem_append_left _ hm),
    clear post (fun _ hm => List.mem_append_right _ hm),hit]

/-- Exactly one selected product occurs at this physical endpoint and its actual inverse
pairing with its partner evaluates to zero. -/
def MissedLeaf (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length) : Prop :=
  ∃ (pre : List Row) (r : Row) (post : List Row) (x y : LinVec) (hx : x∈ks),
    rs=pre++r::post ∧ i=index ks x hx ∧ x≠y ∧ charBit f r.tag=true ∧
      ((r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x)) ∧
      (∀ s∈pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x) ∧
      pairing y (applyForm (invForm f) x)=false

/-- For 33 active operands, failed physical leaves can consume at most the two ends
of one component plus the total branch excess of the selected raw product occurrences. -/
theorem physical_budget (ks : List LinVec) (len : ks.length=33) (f : Fin 16) (hf : 0<f.val)
    (rs : List Row) (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (failed : List (Fin ks.length)) (nd : failed.Nodup) (miss : ∀ i∈failed, MissedLeaf ks f rs i) :
    failed.length ≤ 2 + sumList (fun i => selectedDegree ks f rs i-2) (finList ks.length) := by
  apply budget_at_length len f hf (adjacency ks f rs) (directions ks) (symmetric ks f rs)
    (diagonal_zero ks f rs) ((factorization rs f ks cover).trans he) (rawEdges ks f rs)
    (raw_edge_support ks f rs cover) failed nd _ _ (fun i => Nat.le_of_eq (raw_degree_exact ks f rs i cover))
  intro i hi
  obtain ⟨pre,r,post,x,y,hx,rfl,rfl,hne,lit,ori,alone,hm⟩ := miss i hi
  have hmem : r∈pre++r::post := List.mem_append_right _ (List.Mem.head _)
  obtain ⟨hu,hv⟩ := cover r hmem lit
  have hy : y∈ks := by rcases ori with ⟨_,e⟩ | ⟨e,_⟩; exact e ▸ hv; exact e ▸ hu
  refine ⟨(raw_degree_exact _ _ _ _ cover).trans (leaf_degree_one _ _ _ _ _ _ _ hx hne lit ori alone),
    index ks y hy,physical_leaf_row _ _ _ _ _ _ _ hx hy hne lit ori alone,?_⟩
  rw [direction_index,direction_index,hm]

/-- The near-character budget at the actual locked program entry point. The product tagging
is independent of the character; the graph, null vector, and directions are derived internally. -/
theorem program_near_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), (∀ r∈rs, r.u∈ks ∧ r.v∈ks) → ∀ f : Fin 16, 0<f.val →
        let as := active rs f ks
        as.length=33 → ∀ failed : List (Fin as.length), failed.Nodup →
        (∀ i∈failed, MissedLeaf as f rs i) →
        failed.length ≤ 2 + sumList (fun i => selectedDegree as f rs i-2) (finList as.length) := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks hk f hf len fs nd hfs =>
    physical_budget _ len f hf rs (he f) (active_cover rs f ks hk) fs nd hfs⟩

end Matmul4x4.Proofs.PhysicalCharacterBudget
end
