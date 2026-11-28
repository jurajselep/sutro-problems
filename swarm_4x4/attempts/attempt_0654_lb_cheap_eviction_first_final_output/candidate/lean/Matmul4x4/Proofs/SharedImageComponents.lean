import Matmul4x4.Proofs.PhysicalBranchTotals
import Matmul4x4.Proofs.LeafEndpointProfile

namespace Matmul4x4.Proofs.SharedImageComponents
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection SharedImageLeaf
open TaggedAdjacency ConnectedLeafBudget PhysicalCharacterBudget InverseLeaf

private def prepend {n : Nat} (b : Bool) (v : Cube n) : Cube (n+1) :=
  fun i => Fin.cases b v i

private def cubes : (n : Nat) → List (Cube n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (cubes n).map (prepend false) ++ (cubes n).map (prepend true)

private theorem cubes_mem {n : Nat} (x : Cube n) : x ∈ cubes n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i : Fin 0 => Fin.elim0 i)
  | succ n ih =>
    let t : Cube n := fun i => x i.succ
    have ht : prepend (x 0) t = x := funext (Fin.cases rfl (fun _ => rfl))
    rw [← ht]
    rw [cubes, List.mem_append]
    cases x 0
    · exact Or.inl (List.mem_map.mpr ⟨t, ih t, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨t, ih t, rfl⟩)

private theorem cubes_nodup (n : Nat) : (cubes n).Nodup := by
  induction n with
  | zero => simp [cubes]
  | succ n ih =>
    rw [cubes, List.nodup_append]
    have mapped (b : Bool) : ((cubes n).map (prepend b)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun h e => h (funext fun i => congrFun e i.succ)))
    refine ⟨mapped false, mapped true, ?_⟩
    intro a ha b hb eq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (congrFun eq 0)

private theorem cubes_length (n : Nat) : (cubes n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubes, ih, Nat.pow_succ, Nat.mul_two]

private theorem bits_le {m n : Nat} (g : Cube m → Cube n)
    (injective : ∀ {a b}, g a = g b → a = b) : m ≤ n := by
  have nd : ((cubes m).map g).Nodup :=
    List.pairwise_map.mpr ((cubes_nodup m).imp (fun h eq => h (injective eq)))
  have h := nd.length_le_of_subset (show (cubes m).map g ⊆ cubes n from fun x _ => cubes_mem x)
  simpa only [List.length_map, cubes_length, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using h

private theorem act_xor {n m : Nat} (M : Matrix n m) (x y : Cube m) :
    act M (fun i => bxor (x i) (y i)) = fun j => bxor (act M x j) (act M y j) := by
  funext j
  simp only [act, and_bxor_distrib_left, parity_xor]

private theorem mul_zero_of_columns {n m k : Nat} (M : Matrix n m) (Z : Matrix m k)
    (zero : ∀ c, act M (fun i => Z i c) = fun _ => false) :
    mul M Z = fun _ _ => false := by
  funext i c
  exact congrFun (zero c) i

private theorem fin_nodup (k : Nat) : (finList k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [finList, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i hi,
      List.pairwise_map.mpr (ih.imp (fun h e => h (Fin.succ_inj.mp e)))⟩

private theorem parity_single {k : Nat} (i : Fin k) (x : Cube k) :
    parity (finList k) (fun j => (i == j) && x j) = x i := by
  have single (xs : List (Fin k)) (nd : xs.Nodup) :
      parity xs (fun j => (i == j) && x j) = (decide (i ∈ xs) && x i) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [parity_cons, ih (List.nodup_cons.mp nd).2]
      by_cases eq : i = a
      · subst a
        simp [(List.nodup_cons.mp nd).1, bxor_false]
      · simp [beq_false_of_ne' eq, eq, false_bxor]
  simpa only [mem_finList, decide_true, Bool.true_and] using single (finList k) (fin_nodup k)

private theorem act_unit_rows {n k : Nat} (Z : Matrix n k) (p : Fin k → Fin n)
    (pivot : ∀ i j, Z (p i) j = (i == j)) (x : Cube k) (i : Fin k) :
    act Z x (p i) = x i := by
  simpa only [act, pivot] using parity_single i x

/-- A section of the compressed map and the disjoint null vectors together
encode independent bits in the physical vertex coordinates. -/
theorem dimension_charge {n m k : Nat} (M : Matrix n n) (read : Cube n → Cube m)
    (lift : Cube m → Cube n) (right : ∀ x, read (act M (lift x)) = x)
    (Z : Matrix n k) (p : Fin k → Fin n)
    (pivot : ∀ i j, Z (p i) j = (i == j))
    (zero : ∀ c, act M (fun i => Z i c) = fun _ => false) : m + k ≤ n := by
  let data (v : Cube (m+k)) : Cube m := fun j => v (j.castAdd k)
  let keys (v : Cube (m+k)) : Cube k := fun j => v (j.natAdd m)
  let enc (v : Cube (m+k)) : Cube n :=
    fun j => bxor (lift (data v) j) (act Z (keys v) j)
  have clear (v : Cube k) : act M (act Z v) = fun _ => false := by
    rw [act_mul, mul_zero_of_columns M Z zero]
    funext i
    simp [act, parity_false]
  have recover (v : Cube (m+k)) : read (act M (enc v)) = data v := by
    unfold enc
    rw [act_xor, clear]
    simpa only [bxor_false] using right (data v)
  apply bits_le enc
  intro a b h
  have hd : data a = data b := by
    simpa only [recover] using congrArg (fun w => read (act M w)) h
  have hk : keys a = keys b := by
    funext i
    have e := congrFun h (p i)
    change bxor (lift (data a) (p i)) (act Z (keys a) (p i)) =
      bxor (lift (data b) (p i)) (act Z (keys b) (p i)) at e
    rw [hd, act_unit_rows Z p pivot, act_unit_rows Z p pivot] at e
    generalize lift (data b) (p i) = l at e
    cases l <;> cases ha : keys a i <;> cases hb : keys b i <;> simp_all [bxor]
  funext i
  exact Fin.addCases (fun j => congrFun hd j) (fun j => congrFun hk j) i

private theorem dot_comm {n : Nat} (u v : Cube n) : dot u v = dot v u := by
  unfold dot
  apply parity_congr
  intro i _
  exact Bool.and_comm _ _

private theorem dot_xor {n : Nat} (u v w : Cube n) :
    dot (fun i => bxor (u i) (v i)) w = bxor (dot u w) (dot v w) := by
  simp only [dot, Bool.and_comm _ (w _), and_bxor_distrib_left, parity_xor]

private theorem dot_unit {n : Nat} (i : Fin n) (v : Cube n) : dot (unit i) v = v i := by
  exact parity_single i v

/-- A failed leaf gives a specific nonzero left-null witness. The row of
the complementary image projector at that leaf provides the witness, so
no rank-nullity theorem or choice of a nullspace basis is required. -/
theorem kernel_of_failed_leaf {n : Nat} (A : Matrix n n) (X : Matrix 32 n)
    (inv : Matrix 32 32) (right : ∀ v, act X (act A (act (transpose X) (act inv v))) = v)
    (code : Cube n → Cube 32)
    (inj : ∀ a b, code (act A a) = code (act A b) → act A a = act A b)
    (i : Fin n)
    (failed : act A (act (transpose X) (act inv (act X (unit i)))) i = false) :
    ∃ z : Cube n, z i = true ∧ act (transpose A) z = fun _ => false := by
  let z : Cube n := fun j => bxor (unit i j)
    (act (transpose X) (act (transpose inv) (act X (act (transpose A) (unit i)))) j)
  have eval (w : Cube n) :
      dot z w = bxor (w i) (act A (act (transpose X) (act inv (act X w))) i) := by
    unfold z
    rw [dot_xor, dot_unit, ← dot_act X, ← dot_act inv]
    rw [show X = transpose (transpose X) from rfl, ← dot_act (transpose X)]
    rw [← dot_act A, dot_unit]
    rfl
  refine ⟨z, ?_, ?_⟩
  · rw [← dot_unit i z, dot_comm, eval, failed]
    simp [unit,bxor]
  · funext j
    change act (transpose A) z j = false
    rw [← dot_unit j (act (transpose A) z), dot_comm, ← dot_act A]
    change dot z (act A (unit j)) = false
    rw [eval]
    rw [image_identity (act A) (act X) (act (transpose X)) (act inv) code inj right]
    exact bxor_self _

private theorem reach_join {V : Type} {es : List (V × V)} {a b c : V}
    (ab : Reach es a b) (bc : Reach es b c) : Reach es a c := by
  induction bc with
  | here => exact ab
  | step _ edge ih => exact ih.step edge

private theorem reach_flip {V : Type} {es : List (V × V)} {a b : V}
    (ab : Reach es a b) : Reach es b a := by
  induction ab with
  | here => exact .here
  | step _ edge ih => exact reach_join (Reach.here.step edge.symm) ih

private def reachSetoid {V : Type} (es : List (V × V)) : Setoid V :=
  ⟨Reach es, ⟨fun _ => .here, reach_flip, reach_join⟩⟩

private def unique {V : Type} [DecidableEq V] : List V → List V
  | [] => []
  | v :: vs => if v ∈ vs then unique vs else v :: unique vs

private theorem unique_mem {V : Type} [DecidableEq V] (vs : List V) (v : V) :
    v ∈ unique vs ↔ v ∈ vs := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    by_cases h : w ∈ vs
    · simp only [unique, h, ite_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · exact h
        · exact hm
    · simp [unique, h, ih]

private theorem unique_nodup {V : Type} [DecidableEq V] (vs : List V) :
    (unique vs).Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    by_cases h : v ∈ vs <;> simp [unique, h, ih, unique_mem]

private theorem group_sum {V K : Type} [DecidableEq K]
    (label : V → K) (weight : V → Nat) (vertices : List V) (labels : List K)
    (nd : labels.Nodup) :
    sumList (fun c => sumList weight (vertices.filter (fun v => decide (label v = c)))) labels =
      sumList weight (vertices.filter (fun v => decide (label v ∈ labels))) := by
  induction labels with
  | nil =>
    have empty : vertices.filter (fun v => decide (label v ∈ ([] : List K))) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    rw [empty]
    rfl
  | cons c cs ih =>
    rw [sumList_cons, ih (List.nodup_cons.mp nd).2]
    rw [filter_partition_sumList weight (fun v => decide (label v = c))
      (fun v => decide (label v ≠ c))
      (vertices.filter (fun v => decide (label v ∈ c :: cs))) (by simp)]
    simp only [List.filter_filter]
    congr 1
    · apply congrArg (sumList weight)
      apply List.filter_congr
      intro v _
      by_cases h : label v = c <;> simp [h]
    · apply congrArg (sumList weight)
      apply List.filter_congr
      intro v _
      by_cases h : label v = c
      · simp [h, (List.nodup_cons.mp nd).1]
      · simp [h]

private theorem degree_filtered {V : Type} [DecidableEq V]
    (keep : V × V → Bool) (es : List (V × V)) (v : V)
    (incident : ∀ e ∈ es, v=e.1 ∨ v=e.2 → keep e = true) :
    degree (es.filter keep) v = degree es v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun f hf => incident f (.tail _ hf))
    by_cases hp : keep e = true
    · simp only [List.filter, hp, degree, sumList_cons] at *
      rw [ht]
    · have left : v ≠ e.1 := fun h => hp (incident e (.head _) (Or.inl h))
      have right : v ≠ e.2 := fun h => hp (incident e (.head _) (Or.inr h))
      simp [List.filter, hp, degree, left, right, sumList] at ht ⊢
      exact ht

/-- Partition the failed leaves into the connected components of the selected
raw slots. Each occupied component admits its own null witness and each
selected branch is charged at most once, including with parallel slots. -/
theorem component_leaf_charge {n m : Nat} (A : Matrix n n)
    (read : Cube n → Cube m) (lift : Cube m → Cube n)
    (right : ∀ x, read (act A (lift x)) = x)
    (es : List (Fin n × Fin n))
    (support : ∀ i j, A i j = true → (i,j) ∈ es ∨ (j,i) ∈ es)
    (failed : List (Fin n)) (nd : failed.Nodup)
    (leaf : ∀ i ∈ failed, degree es i = 1)
    (marked : ∀ i ∈ failed, ∃ z : Cube n, z i = true ∧ act A z = fun _ => false) :
    failed.length + 2*m ≤ 2*n + sumList (fun i => degree es i-2) (finList n) := by
  classical
  let label : Fin n → Quotient (reachSetoid es) := Quotient.mk _
  let labels := unique (failed.map label)
  have lnd : labels.Nodup := unique_nodup _
  let k := labels.length
  have choice (c : Fin k) : ∃ i, i ∈ failed ∧ label i = labels.get c := by
    have hm := (unique_mem _ _).mp (labels.get_mem c)
    exact List.mem_map.mp hm
  let pivot (c : Fin k) := (choice c).choose
  have pivot_mem (c : Fin k) : pivot c ∈ failed := (choice c).choose_spec.1
  have pivot_label (c : Fin k) : label (pivot c) = labels.get c := (choice c).choose_spec.2
  have same (i j : Fin n) : label i = label j ↔ Reach es i j := by
    constructor
    · exact @Quotient.exact _ (reachSetoid es) i j
    · exact @Quotient.sound _ (reachSetoid es) i j
  have edge_label (i j : Fin n) (e : (i,j)∈es ∨ (j,i)∈es) : label i = label j :=
    (same _ _).mpr (Reach.here.step e)
  let z (c : Fin k) := (marked _ (pivot_mem c)).choose
  have z_spec (c : Fin k) : z c (pivot c) = true ∧ act A (z c) = fun _ => false :=
    (marked _ (pivot_mem c)).choose_spec
  let Z : Matrix n k := fun i c => if label i = labels.get c then z c i else false
  have znull (c : Fin k) : act A (fun i => Z i c) = fun _ => false := by
    funext i
    by_cases belongs : label i = labels.get c
    · rw [← congrFun (z_spec c).2 i]
      apply parity_congr
      intro j _
      cases hit : A i j
      · simp
      · have eq := edge_label i j (support _ _ hit)
        simp [Z, eq.symm.trans belongs]
    · change parity (finList n) (fun j => A i j && Z j c) = false
      rw [← parity_false (finList n)]
      apply parity_congr
      intro j _
      cases hit : A i j
      · simp
      · have eq := edge_label i j (support _ _ hit)
        have outside : label j ≠ labels.get c := fun h => belongs (eq.trans h)
        change (true && (if label j = labels.get c then z c j else false)) = false
        rw [ite_eq_right outside]
        rfl
  have pivot_bits (c d : Fin k) : Z (pivot c) d = (c == d) := by
    by_cases eq : c = d
    · subst d
      simp [Z, pivot_label, (z_spec c).1]
    · have getNe : labels.get c ≠ labels.get d := by
        intro h
        apply eq
        apply Fin.ext
        exact lnd.getElem_inj.mp h
      change (if label (pivot c) = labels.get d then z d (pivot c) else false) = (c == d)
      rw [pivot_label, ite_eq_right getNe, beq_false_of_ne' eq]
  have nBudget := dimension_charge A read lift right Z pivot pivot_bits znull
  let branch := fun i => degree es i - 2
  have localBudget (c) : (failed.filter (fun i => decide (label i = c))).length ≤
      2 + sumList branch ((finList n).filter (fun i => decide (label i = c))) := by
    let vs := (finList n).filter (fun i => decide (label i = c))
    let edges := es.filter (fun e => decide (label e.1 = c))
    have vert (i) : i ∈ vs ↔ label i = c := by simp [vs, mem_finList]
    have edge (e) : e ∈ edges ↔ e ∈ es ∧ label e.1 = c := by simp [edges]
    have ends (e) (he : e ∈ edges) : e.1 ∈ vs ∧ e.2 ∈ vs := by
      obtain ⟨hm, hl⟩ := (edge e).mp he
      have eq := edge_label e.1 e.2 (.inl (show (e.1,e.2) ∈ es by simpa using hm))
      exact ⟨(vert _).mpr hl,(vert _).mpr (eq ▸ hl)⟩
    have deg (i) (hi : i ∈ vs) : degree edges i = degree es i := by
      apply degree_filtered
      intro e he h
      have eq := edge_label e.1 e.2 (.inl (show (e.1,e.2) ∈ es by simpa using he))
      rcases h with rfl | rfl
      · exact decide_eq_true ((vert _).mp hi)
      · exact decide_eq_true (eq.trans ((vert _).mp hi))
    have connect (i) (hi : i ∈ vs) (j)
        (hjv : j ∈ vs) : Reach edges i j := by
      have paths (j) (path : Reach es i j) : Reach edges i j ∧ label j = c := by
        induction path with
        | here => exact ⟨.here,(vert _).mp hi⟩
        | @step a b _ adj ih =>
          have eq := edge_label a b adj
          refine ⟨ih.1.step ?_, eq ▸ ih.2⟩
          rcases adj with h | h
          · exact .inl ((edge _).mpr ⟨h,ih.2⟩)
          · exact .inr ((edge _).mpr ⟨h,eq ▸ ih.2⟩)
      exact (paths j ((same _ _).mp (((vert _).mp hi).trans ((vert _).mp hjv).symm))).1
    have fails (i) (hi : i ∈ failed.filter (fun i => decide (label i = c))) :
        i ∈ vs ∧ degree edges i = 1 := by
      obtain ⟨hm, hlabel⟩ := List.mem_filter.mp hi
      have hv := (vert i).mpr (of_decide_eq_true hlabel)
      exact ⟨hv,(deg _ hv).trans (leaf _ hm)⟩
    exact component_leaf_budget vs edges (List.filter_sublist.nodup (fin_nodup n)) ends
      (connected_of_reach _ _ (fun i hi j hj => connect i hi j hj))
      (failed.filter (fun i => decide (label i = c))) vs (List.filter_sublist.nodup nd)
      fails (List.Subset.refl _) (fun i => degree es i) (fun i hi => Nat.le_of_eq (deg _ hi))
  have failCount := group_sum label (fun _ => 1) failed labels lnd
  simp only [sumList_const, Nat.one_mul] at failCount
  have allLabels : failed.filter (fun v => decide (label v ∈ labels)) = failed := by
    apply List.filter_eq_self.mpr
    intro v hv
    exact decide_eq_true ((unique_mem _ _).mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))
  rw [allLabels] at failCount
  have cost := group_sum label branch (finList n) labels lnd
  have hsum := sumList_le _ _ labels (fun c _ => localBudget c)
  rw [sumList_add, sumList_const, failCount, cost] at hsum
  have hbound := sumList_ge_filter branch (fun v => decide (label v ∈ labels)) (finList n)
  change m + labels.length ≤ n at nBudget
  change failed.length + 2*m ≤ 2*n + sumList branch (finList n)
  omega


variable [DecidableEq LinVec]

/-- The component bound applies to the actual selected slots, even if a
selector uses more than 33 directions. Rank 32 is expressed by an injective
32-bit code on the image, and the target supplies the reverse rank bound. -/
theorem tagged_failure_charge (ks : List LinVec) (f : Fin 16) (hf : 0 < f.val)
    (rs : List Row) (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (inj : ∀ a b, code (act (adjacency ks f rs) a) = code (act (adjacency ks f rs) b) →
      act (adjacency ks f rs) a = act (adjacency ks f rs) b)
    (failed : List (Fin ks.length)) (nd : failed.Nodup)
    (missed : ∀ i ∈ failed, MissedLeaf ks f rs i) :
    failed.length + 64 ≤ 2*ks.length +
      sumList (fun i => selectedDegree ks f rs i - 2) (finList ks.length) := by
  let A := adjacency ks f rs
  let X := directions ks
  let inv := invForm f
  let lift := fun x => act (transpose X) (act inv x)
  have right (x : Cube 32) : act X (act A (lift x)) = x := by
    dsimp only [lift]
    rw [act_mul A (transpose X), act_mul X,
      show mul X (mul A (transpose X)) = omegaMat4 (f16Mat f) from
        (factorization rs f ks cover).trans he]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm inv x) = x
    rw [← form_eq]
    exact apply_inverse f hf x
  have extraction (i) (hi : i ∈ failed) :
      degree (rawEdges ks f rs) i = 1 ∧ ∃ z : Cube ks.length, z i = true ∧ act A z = fun _ => false := by
    obtain ⟨pre,r,post,x,y,hx,hrows,hi,ne,lit,orient,alone,fail⟩ := missed i hi
    have rc : r ∈ rs := hrows ▸ List.mem_append_right _ (List.Mem.head _)
    obtain ⟨hu,hv⟩ := cover r rc lit
    have hy : y ∈ ks := orient.elim (fun e => e.2 ▸ hv) (fun e => e.1 ▸ hu)
    subst i
    have row : ∀ j, A (index ks x hx) j = (index ks y hy == j) := by
      simpa only [A,hrows] using physical_leaf_row ks f pre r post x y hx hy ne lit orient alone
    have col : act X (unit (index ks x hx)) = x := by
      funext j
      have calcEntry := parity_single (index ks x hx) (fun k => directions ks j k)
      change _ = ks.get (index ks x hx) j at calcEntry
      rw [show ks.get (index ks x hx) = x from direction_index ks x hx] at calcEntry
      simpa only [act, unit, Bool.and_comm, X] using calcEntry
    have missing : act A (lift (act X (unit (index ks x hx)))) (index ks x hx) = false := by
      rw [col]
      have entry : act A (lift x) (index ks x hx) = lift x (index ks y hy) := by
        exact by
          unfold act
          rw [parity_congr _ (fun j _ => by rw [row])]
          exact parity_single _ _
      rw [entry]
      change parity (finList 32) (fun k => ks.get (index ks y hy) k && applyForm inv x k) = false
      rw [show ks.get (index ks y hy) = y from direction_index ks y hy]
      exact fail
    obtain ⟨z, hz, hkernel⟩ := kernel_of_failed_leaf A X inv right code inj _ missing
    have symmetricA : transpose A = A := funext fun i => funext fun j => symmetric ks f rs j i
    rw [symmetricA] at hkernel
    exact ⟨(raw_degree_exact ks f rs _ cover).trans
      (hrows ▸ leaf_degree_one ks f pre r post x y hx ne lit orient alone),z,hz,hkernel⟩
  have bound := component_leaf_charge A (act X) lift right (rawEdges ks f rs)
    (raw_edge_support ks f rs cover) failed nd (fun i hi => (extraction i hi).1)
    (fun i hi => (extraction i hi).2)
  simpa only [raw_degree_exact ks f rs _ cover] using bound


open GlobalEndpointBudget EndpointStarBudget

private def tagXor (a b : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

omit [DecidableEq LinVec] in
private theorem tagXor_eval : ∀ f a b : Fin 16,
    charBit f (tagXor a b) = bxor (charBit f a) (charBit f b) := by decide

omit [DecidableEq LinVec] in
private theorem tag_hits : ∀ t : Fin 16,
    sumList (fun f => b2n (charBit f t)) (finList 16) ≤ 8 := by decide

omit [DecidableEq LinVec] in
private theorem count_filter {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = sumList (fun x => b2n (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h,ih,b2n,Nat.add_comm]

omit [DecidableEq LinVec] in
private theorem tag_parity (ts : List (Fin 16)) (f : Fin 16) :
    charBit f (ts.foldr tagXor 0) = ((ts.filter (charBit f)).length % 2 == 1) := by
  induction ts with
  | nil =>
    have dark : ∀ f : Fin 16, charBit f 0 = false := by decide
    exact dark f
  | cons t ts ih =>
    simp only [List.foldr_cons, tagXor_eval, ih]
    cases h : charBit f t with
    | false => simp [h,false_bxor]
    | true =>
      simp only [h, List.filter_cons_of_pos, List.length_cons]
      have rem : (ts.filter (charBit f)).length % 2 = 0 ∨
          (ts.filter (charBit f)).length % 2 = 1 := by omega
      rcases rem with he|he
      · have h' : ((ts.filter (charBit f)).length + 1) % 2 = 1 := by omega
        simp [he,h',bxor]
      · have h' : ((ts.filter (charBit f)).length + 1) % 2 = 0 := by omega
        simp [he,h',bxor]

omit [DecidableEq LinVec] in
private theorem scale_sum {α : Type} (xs : List α) (w : α → Nat) (k : Nat) :
    sumList (fun i => k*w i) xs = k * sumList w xs := by
  induction xs <;> simp [Nat.mul_add, *]

omit [DecidableEq LinVec] in
/-- A selector that hits exactly one slot also hits the XOR of its tags.
That observation bounds the one-slot term for stars of arbitrary degree. -/
theorem star_combined (ts : List (Fin 16)) :
    2*weight ts + sumList (fun f => (ts.filter (charBit f)).length-2) (finList 16) ≤
      8 + 8*ts.length := by
  let chars := finList 16
  let d := fun f => (ts.filter (charBit f)).length
  have per (f : Fin 16) : 2*b2n (ts.any (charBit f)) + (d f-2) ≤
      d f + b2n (charBit f (ts.foldr tagXor 0)) := by
    rw [tag_parity]
    cases h : ts.any (charBit f) with
    | false => simp [b2n]; omega
    | true =>
      have pos : 0 < d f := by
        obtain ⟨t, ht, lit⟩ := List.any_eq_true.mp h
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht,lit⟩)
      by_cases one : d f = 1
      · change 2 + (d f-2) ≤ d f + b2n (d f % 2 == 1)
        simp [one,b2n]
      · have two : 2 ≤ d f := by omega
        change 2 + (d f-2) ≤ _
        omega
  have h := sumList_le _ _ chars (fun f _ => per f)
  rw [sumList_add, sumList_add, scale_sum] at h
  have slots : sumList d chars ≤ 8*ts.length := by
    dsimp only [d]
    simp only [count_filter]
    rw [swap chars ts (fun f t => b2n (charBit f t))]
    exact Nat.le_trans (sumList_le _ (fun _ => 8) ts (fun t _ => tag_hits t)) (by rw [sumList_const]; exact Nat.le_refl _)
  have once := tag_hits (ts.foldr tagXor 0)
  change 2*weight ts + sumList (fun f => (ts.filter (charBit f)).length-2) (finList 16) ≤
    sumList d chars + sumList (fun f => b2n (charBit f (ts.foldr tagXor 0))) (finList 16) at h
  omega

/-- Sum actual physical failures over the common pencil. This uses each
selector's raw branch excess, including selectors with many active vertices. -/
theorem rank32_pencil (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (expansion : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (rank32 : ∀ f : Fin 16, 0 < f.val →
      let as := active rs f ks
      let A := adjacency as f rs
      ∃ code : Cube as.length → Cube 32,
        ∀ a b, code (act A a) = code (act A b) → act A a = act A b) :
    960 + 2*(AllLeafFailures.leaves rs ks).length ≤ 8*ks.length + 16*rs.length := by
  let chars := finList 16
  let size := fun f => (active rs f ks).length
  let branch := fun f => sumList (fun k => (((tags rs k).filter (charBit f)).length-2)) ks
  let base := fun f : Fin 16 => if f = 0 then 0 else 64
  have localCap (f : Fin 16) : AllLeafFailures.misses rs ks f + base f ≤ 2*size f + branch f := by
    by_cases hz : f = 0
    · subst f
      have empty : ((AllLeafFailures.leaves rs ks).filter (AllLeafFailures.fails rs 0)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        cases hm : AllLeafFailures.fails rs 0 x
        · decide
        · have pos := (AllLeafFailures.fail_excess rs ks 0 x expansion cover hx hm).1
          omega
      simp [base,AllLeafFailures.misses,empty]
    · have pos : 0<f.val := Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))
      obtain ⟨code,inj⟩ := rank32 f pos
      obtain ⟨ids,hn,hl,hm⟩ := AllLeafFailures.physical_failure_list rs ks f cover
      have bound := tagged_failure_charge _ f pos rs (expansion f) (active_cover rs f ks cover)
        code inj ids hn hm
      rw [hl, selected_total ks rs nd f] at bound
      simpa only [base, ite_eq_right hz, size, branch] using bound
  have total := sumList_le _ _ chars (fun f _ => localCap f)
  rw [sumList_add, sumList_add, scale_sum] at total
  have baseTotal : sumList base chars = 960 := by decide
  rw [baseTotal] at total
  have inc := incidence_total ks rs nd
  change sumList size chars = sumList (fun v => weight (tags rs v)) ks at inc
  rw [inc] at total
  have branchSum : sumList branch chars =
      sumList (fun k => sumList (fun f => (((tags rs k).filter (charBit f)).length-2)) chars) ks :=
    swap _ _ _
  rw [branchSum, ←scale_sum, ←sumList_add] at total
  have stars := sumList_le _ _ ks (fun k _ => star_combined (tags rs k))
  have starsBound := Eq.trans (sumList_add
    (fun _ : LinVec => 8) (fun k => 8*(tags rs k).length) ks)
    (by rw [sumList_const, scale_sum, degree_total ks rs nd cover])
  rw [starsBound] at stars
  change sumList (fun k => 2*weight (tags rs k) +
    sumList (fun f => ((tags rs k).filter (charBit f)).length-2) chars) ks ≤ _ at stars
  have minimum := AllLeafFailures.total_min rs ks
  change 2*(AllLeafFailures.leaves rs ks).length ≤ sumList (AllLeafFailures.misses rs ks) chars at minimum
  omega

omit [DecidableEq LinVec] in
/-- The common-map budget excludes six archived count profiles when each
rank equals 32. The leaf floor allows zero-tag slots. -/
theorem six_profiles (p d leaves z : Nat)
    (floor : 2*d ≤ 2*p + leaves + z) (zeroCharge : 480 + 8*z ≤ 4*d + 8*p)
    (budget : 960 + 2*leaves ≤ 8*d + 16*p)
    (profile : (p = 36 ∧ (d = 51 ∨ d = 52)) ∨ (p = 37 ∧ d = 48) ∨
        (p = 38 ∧ (d = 46 ∨ d = 47)) ∨ (p = 39 ∧ d = 43)) : False := by
  rcases profile with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- Every realization of the listed profiles requires positive adjacency
rank surplus in at least one character, under the common operand map. -/
theorem exclude_rank32_profiles (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (expansion : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (used : ∀ k ∈ ks, 0 < ContractedEndpointBudget.degree rs k)
    (rank32 : ∀ f : Fin 16, 0 < f.val →
      let as := active rs f ks
      let A := adjacency as f rs
      ∃ code : Cube as.length → Cube 32,
        ∀ a b, code (act A a) = code (act A b) → act A a = act A b)
    (cases : let p := rs.length; let d := ks.length
      (p = 36 ∧ (d = 51 ∨ d = 52)) ∨ (p = 37 ∧ d = 48) ∨
        (p = 38 ∧ (d = 46 ∨ d = 47)) ∨ (p = 39 ∧ d = 43)) : False := by
  obtain ⟨deg,_,spent,_,_⟩ := ContractedEndpointBudget.profile ks rs nd expansion cover
    used 0 (Nat.zero_le _) (fun _ => []) (fun _ => List.nodup_nil) (by simp)
  have lower := ContractedEndpointBudget.leaf_lower ks rs nd used
  have upper := rank32_pencil rs ks nd expansion cover rank32
  apply six_profiles rs.length ks.length (AllLeafFailures.leaves rs ks).length
    (ContractedEndpointBudget.Z rs ks) _ _ upper cases
  · omega
  · omega

end Matmul4x4.Proofs.SharedImageComponents
