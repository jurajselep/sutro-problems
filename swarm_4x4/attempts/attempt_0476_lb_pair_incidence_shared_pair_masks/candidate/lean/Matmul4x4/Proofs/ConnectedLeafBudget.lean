import Matmul4x4.Proofs.Pigeonhole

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
