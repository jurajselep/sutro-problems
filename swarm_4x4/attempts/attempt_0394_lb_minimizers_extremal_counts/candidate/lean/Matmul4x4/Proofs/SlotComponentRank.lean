import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.ParitySupport

namespace Matmul4x4.Proofs.SlotComponentRank
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection SharedImageLeaf
open TaggedAdjacency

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

/-- A component witness is a kernel vector of a diagonal block of
the actual parity adjacency. Coordinates outside its region are zero. -/
def ComponentWitness {n : Nat} (M : Matrix n n) (region z : Cube n) (p : Fin n) : Prop :=
  region p = true ∧ z p = true ∧
    (∀ i, region i = false → z i = false) ∧
    (∀ i j, region i = false → region j = true → M i j = false) ∧
    (∀ i, region i = true → act M z i = false)

private theorem component_kernel {n : Nat} {M : Matrix n n} {r z : Cube n} {p : Fin n}
    (h : ComponentWitness M r z p) : act M z = fun _ => false := by
  funext i
  cases hi : r i
  · unfold act
    rw [← parity_false (finList n)]
    apply parity_congr
    intro j _
    cases hj : r j
    · simp [h.2.2.1 j hj]
    · simp [h.2.2.2.1 i j hi hj]
  · exact h.2.2.2.2 i hi

/-- The image of a binary matrix admits this certificate for every width
up to its rank, by lifting independent image vectors. -/
def ImageWidth {n : Nat} (M : Matrix n n) (m : Nat) : Prop :=
  ∃ (lift : Cube m → Cube n) (read : Cube n → Cube m), ∀ x, read (act M (lift x)) = x

/-- A singular diagonal block charges one unit of vertex budget in addition
to the certified image width. -/
theorem component_rank_charge {n m k : Nat} (M : Matrix n n)
    (width : ImageWidth M m) (region z : Fin k → Cube n) (p : Fin k → Fin n)
    (block : ∀ c, ComponentWitness M (region c) (z c) (p c))
    (disjoint : ∀ c d, c ≠ d → ∀ i, region c i = true → region d i = false) :
    m + k ≤ n := by
  obtain ⟨lift, read, right⟩ := width
  refine dimension_charge M read lift right (fun i c => z c i) p ?_ ?_
  · intro i j
    by_cases eq : i = j
    · subst j
      simpa using (block i).2.1
    · simpa only [beq_false_of_ne' eq] using (block j).2.2.1 (p i) (disjoint i j eq _ (block i).1)
  · intro c
    exact component_kernel (block c)


/-- The actual tagged list has image width at least 32 on each nonzero
character. The proof uses the same direction matrix as the graph. -/
theorem active_image_width [DecidableEq LinVec] (rows : List Row) (ks : List LinVec)
    (cover : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks)
    (f : Fin 16) (hf : 0 < f.val)
    (expansion : selected f rows = omegaMat4 (f16Mat f)) :
    ImageWidth (adjacency (active rows f ks) f rows) 32 := by
  let as := active rows f ks
  let X := directions as
  let M := adjacency as f rows
  have factor : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f) :=
    (factorization rows f as (active_cover rows f ks cover)).trans expansion
  refine ⟨fun v => act (transpose X) (applyForm (invForm f) v), act X, ?_⟩
  intro v
  rw [act_mul M (transpose X), act_mul X, factor]
  change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v) = v
  rw [← form_eq]
  exact apply_inverse f hf v

/-- Each disjoint singular region uses one active operand direction beyond
the 32 directions required by the invertible target. -/
theorem active_component_charge [DecidableEq LinVec] (rows : List Row) (ks : List LinVec)
    (cover : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks)
    (f : Fin 16) (hf : 0 < f.val)
    (expansion : selected f rows = omegaMat4 (f16Mat f))
    {k : Nat} (region z : Fin k → Cube (active rows f ks).length)
    (p : Fin k → Fin (active rows f ks).length)
    (block : ∀ c, ComponentWitness (adjacency (active rows f ks) f rows) (region c) (z c) (p c))
    (disjoint : ∀ c d, c ≠ d → ∀ i, region c i = true → region d i = false) :
    32 + k ≤ (active rows f ks).length :=
  component_rank_charge _ (active_image_width rows ks cover f hf expansion) region z p block disjoint

/-- A valid program supplies one tagging of its exact ordered operand list
for which the singular-component charge holds across the pencil. -/
theorem program_component_charge [DecidableEq LinVec] (program : Program)
    (valid : ValidMatmul4x4 program) :
    ∃ rows : List Row, rows.map (fun r => (r.u, r.v)) =
        FourUse.collectEssMulWedgesExact
          (List.zip program.inputs (symbolicInputs 4)) program.ops program.outputs ∧
      (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
      ∀ (ks : List LinVec) (f : Fin 16), 0 < f.val →
        (∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks) →
        ∀ (k : Nat) (region z : Fin k → Cube (active rows f ks).length)
          (p : Fin k → Fin (active rows f ks).length),
        (∀ c, ComponentWitness (adjacency (active rows f ks) f rows) (region c) (z c) (p c)) →
        (∀ c d, c ≠ d → ∀ i, region c i = true → region d i = false) →
        32 + k ≤ (active rows f ks).length := by
  obtain ⟨_, _, _, _, _, run, out⟩ := TierDecomp.unpack_valid program valid
  obtain ⟨rows, operands, expansion⟩ := expansion_exists _ (ExactProducts.spans_outputs program run out)
  refine ⟨rows, operands, expansion, ?_⟩
  intro ks f hf cover k region z p block disjoint
  exact active_component_charge rows ks cover f hf (expansion f) region z p block disjoint

/-- At image width 32, a physical leaf with a unit vector in the adjacency
image must pass the inverse-pairing test. An injective image code is an
upper-rank certificate and applies at any active direction count. -/
theorem pairing_of_leaf_in_image {n : Nat} (M : Matrix n n) (X : Matrix 32 n)
    (f : Fin 16) (hf : 0 < f.val)
    (factor : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f))
    (code : Cube n → Cube 32)
    (injective : ∀ a b, code (act M a) = code (act M b) → act M a = act M b)
    (i j : Fin n) (leaf : ∀ k, M i k = (j == k))
    (inside : ∃ v, act M v = unit i) :
    InverseLeaf.pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i)) = true := by
  obtain ⟨v, hv⟩ := inside
  have right (x : Cube 32) : act X (act M (act (transpose X) (applyForm (invForm f) x))) = x := by
    rw [act_mul M (transpose X), act_mul X, factor]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) x) = x
    rw [← form_eq]
    exact apply_inverse f hf x
  have unique := image_identity (act M) (act X) (act (transpose X))
    (applyForm (invForm f)) code injective right v
  rw [hv] at unique
  have col : act X (unit i) = fun k => X k i := by
    funext k
    simpa only [act, unit, Bool.and_comm] using parity_single i (fun j => X k j)
  rw [col] at unique
  let z := act (transpose X) (applyForm (invForm f) (fun k => X k i))
  have row : act M z i = z j := by
    simpa only [act, leaf] using parity_single j z
  have eq : act M z i = true := by simpa [unit, z] using congrFun unique i
  rw [row] at eq
  simpa [z, act, transpose, InverseLeaf.pairing] using eq

/-- A failed physical leaf supplies a unit vector outside the image of the
actual parity adjacency, even at active sizes above 33. -/
theorem missed_slot_leaf_outside_image [DecidableEq LinVec] (ks : List LinVec)
    (f : Fin 16) (hf : 0 < f.val) (pre : List Row) (r : Row) (post : List Row)
    (x y : LinVec) (hx : x ∈ ks) (hy : y ∈ ks) (hne : x ≠ y)
    (lit : charBit f r.tag = true)
    (orientation : (r.u = x ∧ r.v = y) ∨ (r.u = y ∧ r.v = x))
    (alone : ∀ s ∈ pre ++ post, charBit f s.tag = true → s.u ≠ x ∧ s.v ≠ x)
    (expansion : selected f (pre ++ r :: post) = omegaMat4 (f16Mat f))
    (cover : ∀ s ∈ pre ++ r :: post, charBit f s.tag = true → s.u ∈ ks ∧ s.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (codeInj : let M := adjacency ks f (pre ++ r :: post)
      ∀ a b, code (act M a) = code (act M b) → act M a = act M b)
    (miss : InverseLeaf.pairing y (applyForm (invForm f) x) = false) :
    ¬ ∃ w, act (adjacency ks f (pre ++ r :: post)) w = unit (index ks x hx) := by
  intro inside
  have hit := pairing_of_leaf_in_image _ (directions ks) f hf
    ((factorization _ f ks cover).trans expansion) code codeInj _ _
    (physical_leaf_row ks f pre r post x y hx hy hne lit orientation alone) inside
  rw [direction_index, direction_index, miss] at hit
  contradiction

/-- Character action as a fold over the physical slots. Repetition and reversal
are handled inside the XOR fold, and a zero tag supplies a false summand. -/
theorem action_on_slots [DecidableEq LinVec] (ks : List LinVec) (f : Fin 16)
    (rows : List Row) (z : Cube ks.length) (i : Fin ks.length) :
    act (adjacency ks f rows) z i = parity rows (fun r =>
      charBit f r.tag && act (edge ks r.u r.v) z i) := by
  simp only [act, adjacency_entry, ← parity_and]
  rw [parity_swap]
  apply parity_congr
  intro r _
  rw [Bool.and_comm (charBit f r.tag), ← parity_and]
  apply parity_congr
  intro j _
  cases charBit f r.tag <;> cases edge ks r.u r.v i j <;> cases z j <;> rfl

/-- The zero restricted tag leaves the parity adjacency unchanged. -/
theorem zero_slot [DecidableEq LinVec] (ks : List LinVec) (f : Fin 16)
    (pre post : List Row) (r : Row) (tag : r.tag = 0) :
    adjacency ks f (pre ++ r :: post) = adjacency ks f (pre ++ post) := by
  have dark : ∀ f : Fin 16, charBit f 0 = false := by decide
  funext i j
  simp only [adjacency_entry]
  induction pre with
  | nil => simp [tag, dark, false_bxor]
  | cons _ _ ih => simp only [List.cons_append, parity_cons, ih]

/-- Two occurrences with the same character bit cancel on an unordered pair.
The active cover, if computed before this cancellation, still contains the
vertices touched by those occurrences. -/
theorem equal_pair_slots [DecidableEq LinVec] (ks : List LinVec) (f : Fin 16)
    (pre post : List Row) (r s : Row)
    (pair : (r.u = s.u ∧ r.v = s.v) ∨ (r.u = s.v ∧ r.v = s.u))
    (bit : charBit f r.tag = charBit f s.tag) :
    adjacency ks f (pre ++ r :: s :: post) = adjacency ks f (pre ++ post) := by
  have same : edge ks r.u r.v = edge ks s.u s.v := by
    rcases pair with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rw [hu,hv]
    funext i j
    change bxor _ _ = bxor _ _
    exact bxor_comm _ _
  funext i j
  simp only [adjacency_entry]
  induction pre with
  | nil => simp [bit, same, ← bxor_assoc, bxor_self, false_bxor]
  | cons _ _ ih => simp only [List.cons_append, parity_cons, ih]

/-- A parity certificate for the marked vertices of an even run or a full
cycle is read against the supplied slots, including any other components. -/
theorem witness_of_slot_parity [DecidableEq LinVec] (ks : List LinVec) (f : Fin 16)
    (rows : List Row) (region marked : Cube ks.length) (p : Fin ks.length)
    (hp : region p = true) (hm : marked p = true)
    (support : ∀ i, region i = false → marked i = false)
    (cut : ∀ i j, region i = false → region j = true →
      parity rows (fun r => charBit f r.tag && edge ks r.u r.v i j) = false)
    (even : ∀ i, region i = true →
      parity rows (fun r => charBit f r.tag && act (edge ks r.u r.v) marked i) = false) :
    ComponentWitness (adjacency ks f rows) region marked p := by
  refine ⟨hp, hm, support, ?_, ?_⟩
  · simpa only [adjacency_entry] using cut
  · simpa only [action_on_slots] using even

/-- Mark alternate vertices of an even run, or every vertex of a full
cycle. If each row sees zero or two marked neighbors, the mark is a
kernel vector. The neighbor test uses the parity adjacency itself. -/
theorem kernel_of_paired_neighbors {n : Nat} (M : Matrix n n) (mark : Cube n)
    (pairs : ∀ i, (∀ j, (M i j && mark j) = false) ∨
      ∃ u v : Fin n, u ≠ v ∧ ∀ j, (M i j && mark j) = ((u == j) || (v == j))) :
    act M mark = fun _ => false := by
  funext i
  unfold act
  rcases pairs i with empty | ⟨u, v, ne, h⟩
  · simp only [empty, parity_false]
  · have pair (j : Fin n) : ((u == j) || (v == j)) = bxor (u == j) (v == j) := by
      by_cases hu : u = j
      · subst j
        simp [beq_false_of_ne' (Ne.symm ne), bxor_false]
      · simp [beq_false_of_ne' hu, false_bxor]
    have one (t : Fin n) : parity (finList n) (fun j => t == j) = true := by
      simpa only [Bool.and_true] using parity_single t (fun _ => true)
    simp only [h, pair, parity_xor, one, bxor_self]

/-- At zero rank slack, no local singularity witness can be present. -/
theorem no_block_at_full_width {n : Nat} {M : Matrix n n} (width : ImageWidth M n)
    {region z : Cube n} {p : Fin n} (block : ComponentWitness M region z p) : False := by
  have bound := component_rank_charge M width (k := 1) (fun _ => region) (fun _ => z)
    (fun _ => p) (fun _ => block) (fun c d ne => False.elim (ne (Subsingleton.elim c d)))
  omega

/-- One nonzero marker suffices to contradict full image width. -/
theorem no_nonzero_kernel_at_full_width {n : Nat} {M : Matrix n n} (width : ImageWidth M n)
    {z : Cube n} {p : Fin n} (mark : z p = true) (zero : act M z = fun _ => false) : False := by
  apply no_block_at_full_width width (region := fun _ => true) (z := z) (p := p)
  exact ⟨rfl, mark, fun _ h => by contradiction, fun _ _ h => by contradiction,
    fun i _ => congrFun zero i⟩

/-- Attempt 103's path induction applied to a path whose even runs are certified
by witnesses on the active adjacency of the physical slots. -/
theorem odd_path_of_full_width [DecidableEq LinVec] (rows : List Row) (ks : List LinVec)
    (a : Fin 16) (rest : List (Fin 16)) (ha : a ≠ 0)
    (tags : ParitySupport.distinctNext a rest)
    (full : ∀ f, charBit f a = true →
      ImageWidth (adjacency (active rows f ks) f rows) (active rows f ks).length)
    (badRun : ∀ f, charBit f a = true →
      ParitySupport.oddRuns (rest.map (charBit f)) (some true) = false →
      ∃ region z p, ComponentWitness (adjacency (active rows f ks) f rows) region z p) :
    (a :: rest).length % 2 = 1 := by
  have tail := ParitySupport.path_tail_even rest a ha tags fun f h => by
    cases e : ParitySupport.oddRuns (rest.map (charBit f)) (some true)
    · obtain ⟨region, z, p, block⟩ := badRun f h e
      exact False.elim (no_block_at_full_width (full f h) block)
    · rfl
  simp only [List.length_cons]
  omega

private theorem sum_scale {α : Type} (c : Nat) (w : α → Nat) (xs : List α) :
    sumList (fun x => c * w x) xs = c * sumList w xs := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.mul_add]

/-- Aggregate the singular-component charge for actual character adjacencies.
Each local failure bound may use a common physical branch allowance. -/
theorem failure_charge_on_slots [DecidableEq LinVec] (rows : List Row) (ks : List LinVec)
    (chars : List (Fin 16)) (rank count failures : Fin 16 → Nat) (branch : Nat)
    (width : ∀ f ∈ chars, ImageWidth (adjacency (active rows f ks) f rows) (rank f))
    (cert : ∀ f ∈ chars, ∃
      (region z : Fin (count f) → Cube (active rows f ks).length)
      (p : Fin (count f) → Fin (active rows f ks).length),
      (∀ c, ComponentWitness (adjacency (active rows f ks) f rows) (region c) (z c) (p c)) ∧
      (∀ c d, c ≠ d → ∀ i, region c i = true → region d i = false))
    (capacity : ∀ f ∈ chars, failures f ≤ (2+branch) * count f) :
    sumList failures chars ≤ (2+branch) *
      sumList (fun f => (active rows f ks).length - rank f) chars := by
  have localCharge (f) (hf : f ∈ chars) : count f ≤ (active rows f ks).length - rank f := by
    obtain ⟨region, z, p, block, disjoint⟩ := cert f hf
    have h := component_rank_charge _ (width f hf) region z p block disjoint
    omega
  calc
    _ ≤ sumList (fun f => (2+branch) * count f) chars := sumList_le _ _ _ capacity
    _ = (2+branch) * sumList count chars := sum_scale _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (sumList_le _ _ _ localCharge)

/-- The (37,48) rank-major arithmetic consumes the eight units of slack.
Here the failure upper bound is obtained from the physical slots. -/
theorem rank_slack_37_48 [DecidableEq LinVec] (rows : List Row) (ks : List LinVec)
    (chars : List (Fin 16)) (rank count failures : Fin 16 → Nat) (H B : Nat)
    (width : ∀ f ∈ chars, ImageWidth (adjacency (active rows f ks) f rows) (rank f))
    (cert : ∀ f ∈ chars, ∃
      (region z : Fin (count f) → Cube (active rows f ks).length)
      (p : Fin (count f) → Fin (active rows f ks).length),
      (∀ c, ComponentWitness (adjacency (active rows f ks) f rows) (region c) (z c) (p c)) ∧
      (∀ c d, c ≠ d → ∀ i, region c i = true → region d i = false))
    (capacity : ∀ f ∈ chars, failures f ≤ (2+B) * count f)
    (budget : sumList (fun f => (active rows f ks).length - rank f) chars + 2*H + 2*B ≤ 8)
    (leaf : (22+B)*(2-H) ≤ sumList failures chars)
    (two : H=2 → 224 ≤ 6*(26-B)+B+4*sumList failures chars)
    (three : H=3 → 32 ≤ 26-B+sumList failures chars) :
    H=4 ∧ B=0 ∧ ∀ f ∈ chars, ImageWidth (adjacency (active rows f ks) f rows)
      (active rows f ks).length := by
  have failure := failure_charge_on_slots rows ks chars rank count failures B width cert capacity
  let slack := fun f => (active rows f ks).length - rank f
  change sumList slack chars + 2*H + 2*B ≤ 8 at budget
  change sumList failures chars ≤ (2+B)*sumList slack chars at failure
  have contract : H=4 ∧ B=0 ∧ sumList slack chars=0 := by
    have hb : B=0 ∨ B=1 ∨ B=2 ∨ B=3 ∨ B=4 := by omega
    have hh : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
    rcases hb with rfl|rfl|rfl|rfl|rfl <;>
      rcases hh with rfl|rfl|rfl|rfl|rfl <;>
      simp at budget failure leaf two three ⊢ <;> omega
  refine ⟨contract.1, contract.2.1, ?_⟩
  intro f hf
  have leSum {α : Type} (w : α → Nat) (xs : List α) (x : α) (hx : x ∈ xs) :
      w x ≤ sumList w xs := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hm
      · simp
      · have bound := ih hm
        simp only [sumList_cons]
        omega
  have zero := leSum slack chars f hf
  rw [contract.2.2] at zero
  have leRank : rank f ≤ (active rows f ks).length := by
    obtain ⟨lift, read, right⟩ := width f hf
    exact bits_le lift (fun eq => by simpa only [right] using congrArg (fun w => read
      (act (adjacency (active rows f ks) f rows) w)) eq)
  have exactRank : rank f = (active rows f ks).length := by
    dsimp [slack] at zero
    omega
  exact (congrArg (ImageWidth (adjacency (active rows f ks) f rows)) exactRank).mp (width f hf)

/-- Weighted data belong to a component, so equally long cycles can have
different ranks and projection losses. -/
structure CycleBudget where
  sz : Nat
  defect : Nat
  loss : Nat

/-- The path inventory accounts for at least two vertices per path. Each
cycle is charged using attempt 103's local projection-loss inequalities. -/
theorem weighted_path_cycle_37_48 (paths : List Nat) (cycles : List CycleBudget)
    (inventory : sumList id paths + sumList CycleBudget.sz cycles = 48)
    (edgeCount : sumList (fun n => n-1) paths + sumList CycleBudget.sz cycles = 37)
    (pathSize : ∀ n ∈ paths, 2 ≤ n)
    (cycleSize : ∀ c ∈ cycles, 4 ≤ c.sz)
    (defectMax : ∀ c ∈ cycles, c.defect ≤ 2)
    (oddDefect : ∀ c ∈ cycles, c.sz % 2 = 1 → c.defect ≤ 1)
    (loss4 : ∀ c ∈ cycles, c.sz = 4 → c.defect = 2 → 6 ≤ c.loss)
    (loss6 : ∀ c ∈ cycles, c.sz = 6 → c.defect = 2 → 2 ≤ c.loss)
    (projection : 840 + 2 * sumList CycleBudget.loss cycles ≤
      15 * (48 + sumList CycleBudget.defect cycles)) :
    False := by
  have pathEdges (xs : List Nat) (positive : ∀ n ∈ xs, 2 ≤ n) :
      sumList id xs = sumList (fun n => n-1) xs + xs.length := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      have ha := positive a List.mem_cons_self
      have tail := ih (fun n hn => positive n (List.Mem.tail _ hn))
      simp only [sumList_cons, id_eq, List.length_cons] at *
      omega
  have pathCount : paths.length = 11 := by
    have h := pathEdges paths pathSize
    omega
  have pathFootprint := sumList_le (fun _ => 2) id paths pathSize
  rw [sumList_const, pathCount] at pathFootprint
  have localCuts := sumList_le (fun c : CycleBudget => 30 * c.defect)
    (fun c => 9*c.sz + 4*c.loss) cycles
    (fun c h => (ParitySupport.cycle_defect c.sz c.defect c.loss (cycleSize c h)
      (defectMax c h) (oddDefect c h) (loss4 c h) (loss6 c h)).1)
  rw [sumList_add] at localCuts
  simp only [sum_scale] at localCuts
  omega

end Matmul4x4.Proofs.SlotComponentRank
