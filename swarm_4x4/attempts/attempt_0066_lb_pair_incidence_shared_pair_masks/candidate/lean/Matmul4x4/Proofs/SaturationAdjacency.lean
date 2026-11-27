import Matmul4x4.Proofs.PairSaturation

namespace Matmul4x4.Proofs.SaturationAdjacency

open Algebra CharacterRows CharacterCount FieldSpecialization FourUse PairSaturation Pigeonhole
open Matmul4x4.Spec
open Classical

private def xorSum {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x ^^^ acc) 0

private theorem xorSum_add {α : Type} (xs : List α) (f g : α → Nat) :
    xorSum xs (fun x => f x ^^^ g x) = xorSum xs f ^^^ xorSum xs g := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih =>
    change (f x ^^^ g x) ^^^ xorSum xs (fun y => f y ^^^ g y) =
      (f x ^^^ xorSum xs f) ^^^ (g x ^^^ xorSum xs g)
    rw [ih]
    ac_rfl

private theorem xorSum_zero {α : Type} (xs : List α) :
    xorSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [xorSum] using ih

private theorem xorSum_at {α : Type} (xs : List α) (hnd : NoDup xs) (a : α) (v : Nat) :
    xorSum xs (fun x => if x = a then v else 0) = if a ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := hnd
    change (if x = a then v else 0) ^^^
      xorSum xs (fun x => if x = a then v else 0) = _
    rw [ih hs]
    by_cases he : x = a
    · subst x
      simp [hx]
    · simp [he, Ne.symm he]

private noncomputable def directed (a b : LinVec) (w : Nat) (u v : LinVec) : Nat :=
  if u = a ∧ v = b then w else 0

private noncomputable def edge (w : Fin 16 → Nat) (r : Row) (u v : LinVec) : Nat :=
  directed r.u r.v (w r.tag) u v ^^^ directed r.v r.u (w r.tag) u v

/-- Entries of the weighted adjacency matrix. Rows of the exact product list
    contribute with multiplicity, so parallel edges are added in the field. -/
noncomputable def adjacency (w : Fin 16 → Nat) (rows : List Row) (u v : LinVec) : Nat :=
  xorSum rows (fun r => edge w r u v)

/-- Entrywise U A Uᵀ, where the columns of U are the distinct operand directions.
    Both matrix factors have binary entries, embedded in the extension field. -/
def pushForward (keys : List LinVec) (A : LinVec → LinVec → Nat) (i j : Fin 32) : Nat :=
  xorSum keys (fun u => xorSum keys (fun v => if u i && v j then A u v else 0))

private theorem pushForward_add (keys : List LinVec) (A B : LinVec → LinVec → Nat)
    (i j : Fin 32) :
    pushForward keys (fun u v => A u v ^^^ B u v) i j =
    pushForward keys A i j ^^^ pushForward keys B i j := by
  unfold pushForward
  have h (u v : LinVec) : (if u i && v j then A u v ^^^ B u v else 0) =
      (if u i && v j then A u v else 0) ^^^ (if u i && v j then B u v else 0) := by
    cases u i <;> cases v j <;> simp
  simp only [h, xorSum_add]

private theorem pushForward_directed (keys : List LinVec) (hnd : NoDup keys)
    {a b : LinVec} (ha : a ∈ keys) (hb : b ∈ keys) (w : Nat) (i j : Fin 32) :
    pushForward keys (directed a b w) i j = if a i && b j then w else 0 := by
  unfold pushForward
  have hs (u v : LinVec) : (if u i && v j then directed a b w u v else 0) =
      if v = b then (if u = a then (if a i && b j then w else 0) else 0) else 0 := by
    by_cases hu : u = a <;> by_cases hv : v = b <;> simp [directed, hu, hv]
  simp only [hs, xorSum_at keys hnd, ha, hb, ite_true]

private theorem pushForward_edge (keys : List LinVec) (hnd : NoDup keys)
    (w : Fin 16 → Nat) (r : Row) (hu : r.u ∈ keys) (hv : r.v ∈ keys) (i j : Fin 32) :
    pushForward keys (edge w r) i j = if wedge r.u r.v i j then w r.tag else 0 := by
  unfold edge
  rw [pushForward_add, pushForward_directed keys hnd hu hv,
    pushForward_directed keys hnd hv hu]
  unfold wedge
  rw [Bool.and_comm (r.u j) (r.v i)]
  cases (r.u i && r.v j) <;> cases (r.v i && r.u j) <;> simp [bxor]

/-- Expand each exact-list product wedge as two directed adjacency entries. -/
theorem pushForward_adjacency (keys : List LinVec) (hnd : NoDup keys)
    (rows : List Row) (hrows : ∀ r ∈ rows, r.u ∈ keys ∧ r.v ∈ keys)
    (w : Fin 16 → Nat) (i j : Fin 32) :
    pushForward keys (adjacency w rows) i j =
    xorSum rows (fun r => if wedge r.u r.v i j then w r.tag else 0) := by
  induction rows with
  | nil =>
    have h (u v : LinVec) : (if u i && v j then (0 : Nat) else 0) = 0 := by simp
    simp only [pushForward, adjacency, xorSum, List.foldr_nil, h]
    have hzero : ∀ xs : List LinVec, xs.foldr (fun _ (acc : Nat) => 0 ^^^ acc) 0 = 0 :=
      xorSum_zero
    rw [hzero keys, hzero keys]
  | cons r rows ih =>
    have hr := hrows r (List.Mem.head _)
    change pushForward keys (fun u v => edge w r u v ^^^ adjacency w rows u v) i j = _
    rw [pushForward_add, pushForward_edge keys hnd w r hr.1 hr.2,
      ih (fun r h => hrows r (List.Mem.tail _ h))]
    rfl

/-- Zero-weight edges require no endpoints in the indexing list. -/
theorem pushForward_adjacency_supported (keys : List LinVec) (hnd : NoDup keys)
    (rows : List Row) (w : Fin 16 → Nat)
    (hrows : ∀ r ∈ rows, w r.tag ≠ 0 → r.u ∈ keys ∧ r.v ∈ keys)
    (i j : Fin 32) :
    pushForward keys (adjacency w rows) i j =
      xorSum rows (fun r => if wedge r.u r.v i j then w r.tag else 0) := by
  induction rows with
  | nil => exact pushForward_adjacency keys hnd [] (by simp) w i j
  | cons r rows ih =>
    change pushForward keys (fun u v => edge w r u v ^^^ adjacency w rows u v) i j = _
    rw [pushForward_add, ih (fun r h => hrows r (List.Mem.tail _ h))]
    by_cases h : w r.tag = 0
    · have he : edge w r = fun _ _ => 0 := by
        funext u v
        unfold edge directed
        simp only [h, ite_self, Nat.xor_zero]
      rw [he]
      have hzero : pushForward keys (fun _ _ => 0) i j = 0 := by
        simp only [pushForward, ite_self, xorSum_zero]
      simp [h, hzero, xorSum]
    · obtain ⟨hu, hv⟩ := hrows r (List.Mem.head _) h
      rw [pushForward_edge keys hnd w r hu hv]
      rfl

/-- XOR of coefficient words against binary direction columns. In particular,
    this is multiplication by the direction matrix over GF(16) for four-bit words. -/
def pushVector (keys : List LinVec) (c : LinVec → Nat) (i : Fin 32) : Nat :=
  xorSum keys (fun u => if u i then c u else 0)

theorem xorSum_bit {α : Type} (xs : List α) (g : α → Nat) (k : Nat) :
    (xorSum xs g).testBit k =
      xs.foldr (fun x acc => bxor ((g x).testBit k) acc) false := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    change (g x ^^^ xorSum xs g).testBit k = _
    rw [Nat.testBit_xor, ih]
    cases (g x).testBit k <;>
      cases xs.foldr (fun x acc => bxor ((g x).testBit k) acc) false <;> rfl

theorem pushVector_bit (keys : List LinVec) (c : LinVec → Nat) (i : Fin 32) (k : Nat) :
    (pushVector keys c i).testBit k =
      keys.foldr (fun u acc => bxor ((c u).testBit k && u i) acc) false := by
  unfold pushVector
  rw [xorSum_bit]
  have h (u : LinVec) : (if u i then c u else 0).testBit k =
      ((c u).testBit k && u i) := by
    cases u i <;> simp
  simp only [h]

theorem pushVector_add (keys : List LinVec) (c d : LinVec → Nat) (i : Fin 32) :
    pushVector keys (fun x => c x ^^^ d x) i = pushVector keys c i ^^^ pushVector keys d i := by
  unfold pushVector
  have h (u : LinVec) : (if u i then c u ^^^ d u else 0) =
      (if u i then c u else 0) ^^^ (if u i then d u else 0) := by
    cases u i <;> simp
  simp only [h, xorSum_add]

theorem pushVector_sublist {xs keys : List LinVec} (hsub : xs.Sublist keys) (hnd : NoDup keys)
    (c : LinVec → Nat) (hz : ∀ u ∈ keys, u ∉ xs → c u = 0) (i : Fin 32) :
    pushVector keys c i = pushVector xs c i := by
  induction hsub with
  | slnil => rfl
  | cons u h ih =>
    have hu := hz u (List.Mem.head _) (fun hm => hnd.1 (h.subset hm))
    change (if u i then c u else 0) ^^^ pushVector _ c i = _
    rw [hu, ite_self, Nat.zero_xor]
    exact ih hnd.2 (fun v hv hn => hz v (List.Mem.tail _ hv) hn)
  | cons_cons u h ih =>
    change (if u i then c u else 0) ^^^ pushVector _ c i =
      (if u i then c u else 0) ^^^ pushVector _ c i
    rw [ih hnd.2 (fun v hv hn => hz v (List.Mem.tail _ hv) (by
      intro hm
      rcases List.mem_cons.mp hm with he | ht
      · exact hnd.1 (he ▸ hv)
      · exact hn ht))]

/-- The adjoined binary sum acts on one coordinate by ordinary Boolean parity. -/
theorem pushForward_bit (keys : List LinVec) (A : LinVec → LinVec → Nat) (i j : Fin 32) :
    (pushForward keys A i j).testBit 0 =
      keys.foldr (fun u acc => bxor
        (keys.foldr (fun v acc' => bxor ((u i && v j) && (A u v).testBit 0) acc') false)
        acc) false := by
  unfold pushForward
  simp only [xorSum_bit]
  have h (u v : LinVec) : (if u i && v j then A u v else 0).testBit 0 =
      ((u i && v j) && (A u v).testBit 0) := by
    cases u i <;> cases v j <;> simp
  simp only [h]

/-- The selected pushforward can use only the active endpoints. -/
theorem active_pushForward (keys : List LinVec) (hnd : NoDup keys)
    (rows : List Row) (f : Fin 16)
    (hrows : ∀ r ∈ rows, charBit f r.tag = true → r.u ∈ keys ∧ r.v ∈ keys)
    (i j : Fin 32) :
    pushForward keys (adjacency (fun t => (charBit f t).toNat) rows) i j =
      (selectedForm f rows i j).toNat := by
  rw [pushForward_adjacency_supported keys hnd rows _ (fun r hr h => by
    apply hrows r hr
    cases hch : charBit f r.tag
    · exact False.elim (h (by simp [hch]))
    · rfl)]
  clear hrows
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (if wedge r.u r.v i j then (charBit f r.tag).toNat else 0) ^^^
      xorSum rows (fun r => if wedge r.u r.v i j then (charBit f r.tag).toNat else 0) = _
    rw [ih]
    have he : selectedForm f (r :: rows) i j =
        if charBit f r.tag then bxor (wedge r.u r.v i j) (selectedForm f rows i j)
        else selectedForm f rows i j := by
      cases hb : charBit f r.tag <;> simp [selectedForm, hb, qAdd]
    rw [he]
    cases charBit f r.tag <;> cases wedge r.u r.v i j <;>
      cases selectedForm f rows i j <;> rfl

private theorem xorSum_congr {α : Type} (xs : List α) (g h : α → Nat)
    (he : ∀ x ∈ xs, g x = h x) : xorSum xs g = xorSum xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorSum, List.foldr_cons] at *
    rw [he x (List.Mem.head _), ih (fun y hy => he y (List.Mem.tail _ hy))]

private theorem xorSum_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    xorSum xs (fun x => xorSum ys (g x)) =
      xorSum ys (fun y => xorSum xs (fun x => g x y)) := by
  induction xs with
  | nil => exact (xorSum_zero ys).symm
  | cons x xs ih =>
    change xorSum ys (g x) ^^^ xorSum xs _ =
      xorSum ys (fun y => g x y ^^^ xorSum xs (fun a => g a y))
    rw [ih, xorSum_add]

private theorem gate_xor (b : Bool) (a c : Nat) :
    (if b then a ^^^ c else 0) = (if b then a else 0) ^^^ (if b then c else 0) := by
  cases b <;> simp

private theorem gate_sum {α : Type} (b : Bool) (xs : List α) (g : α → Nat) :
    (if b then xorSum xs g else 0) = xorSum xs (fun x => if b then g x else 0) := by
  cases b
  · exact (xorSum_zero xs).symm
  · rfl

private theorem gate_bitxor (a b : Bool) (x : Nat) :
    (if a ^^ b then x else 0) = (if a then x else 0) ^^^ (if b then x else 0) := by
  cases a <;> cases b <;> simp

private theorem xtime_add (a b : Nat) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  have hm (x : Nat) : 2 * x = x <<< 1 := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
  simp only [xtime, hm, Nat.shiftLeft_xor_distrib, Nat.testBit_xor, gate_bitxor]
  ac_rfl

private theorem fmul_add_left (a b c : Nat) : fmul (a ^^^ b) c = fmul a c ^^^ fmul b c := by
  simp only [fmul, xtime_add, gate_xor]
  ac_rfl

private theorem fmul_add_right (a b c : Nat) : fmul a (b ^^^ c) = fmul a b ^^^ fmul a c := by
  simp only [fmul, Nat.testBit_xor, gate_bitxor]
  ac_rfl

private theorem fmul_zero_left (c : Nat) : fmul 0 c = 0 := by
  unfold fmul
  simp only [show xtime 0 = 0 by decide, ite_self, Nat.xor_zero]

private theorem fmul_zero_right (a : Nat) : fmul a 0 = 0 := by
  simp [fmul]

private theorem fmul_sum_left {α : Type} (xs : List α) (g : α → Nat) (c : Nat) :
    fmul (xorSum xs g) c = xorSum xs (fun x => fmul (g x) c) := by
  induction xs with
  | nil => exact fmul_zero_left _
  | cons x xs ih =>
    change fmul (g x ^^^ xorSum xs g) c = fmul (g x) c ^^^ xorSum xs _
    rw [fmul_add_left, ih]

private theorem fmul_sum_right {α : Type} (xs : List α) (g : α → Nat) (a : Nat) :
    fmul a (xorSum xs g) = xorSum xs (fun x => fmul a (g x)) := by
  induction xs with
  | nil => exact fmul_zero_right _
  | cons x xs ih =>
    change fmul a (g x ^^^ xorSum xs g) = fmul a (g x) ^^^ xorSum xs _
    rw [fmul_add_right, ih]

/-- Apply the transpose of the binary direction matrix to an output vector. -/
def pullVector (c : Fin 32 → Nat) (u : LinVec) : Nat :=
  xorSum (finList 32) (fun j => if u j then c j else 0)

/-- Matrix action with the polynomial-basis field product. -/
def weightedApply {α β : Type} (ys : List β) (A : α → β → Nat) (c : β → Nat) (i : α) : Nat :=
  xorSum ys (fun j => fmul (A i j) (c j))

/-- The entrywise identity is also an equality of linear maps in the
    specialization, so it controls the image of the actual composite. -/
theorem pushForward_apply (keys : List LinVec) (A : LinVec → LinVec → Nat)
    (c : Fin 32 → Nat) :
    pushVector keys (weightedApply keys A (pullVector c)) =
      weightedApply (finList 32) (pushForward keys A) c := by
  funext i
  unfold weightedApply pushVector pullVector pushForward
  simp only [fmul_sum_right, fmul_sum_left, gate_sum]
  let g := fun (u v : LinVec) (j : Fin 32) =>
    if u i then fmul (A u v) (if v j then c j else 0) else 0
  change xorSum keys (fun u => xorSum keys (fun v => xorSum (finList 32) (g u v))) = _
  have hswap (u : LinVec) :
      xorSum keys (fun v => xorSum (finList 32) (g u v)) =
        xorSum (finList 32) (fun j => xorSum keys (fun v => g u v j)) :=
    xorSum_swap _ _ _
  simp only [hswap]
  rw [xorSum_swap keys (finList 32)]
  apply xorSum_congr
  intro j _
  apply xorSum_congr
  intro u _
  apply xorSum_congr
  intro v _
  dsimp [g]
  cases u i <;> cases v j <;> simp [fmul_zero_left, fmul_zero_right]

def blockIndex (i : Fin 32) : Fin 8 :=
  if i.val < 16 then ⟨i.val % 4, by omega⟩ else ⟨4 + (i.val - 16) / 4, by omega⟩

def blockScale (i : Fin 32) : Nat :=
  if hi : i.val < 16 then leftFactor ⟨i.val / 4, by omega⟩
  else rightFactor ⟨i.val % 4, by omega⟩

private def blockRow (k : Fin 8) (j : Fin 32) : Nat :=
  if k.val < 4 then
    if 16 ≤ j.val ∧ (j.val - 16) / 4 = k.val then rightFactor ⟨j.val % 4, by omega⟩ else 0
  else
    if hj : j.val < 16 ∧ j.val % 4 + 4 = k.val then leftFactor ⟨j.val / 4, by omega⟩ else 0

set_option maxRecDepth 32768 in
private theorem block_factor (i j : Fin 32) :
    factoredBlock i j = fmul (blockScale i) (blockRow (blockIndex i) j) := by
  have h : (finList 32).all (fun i => (finList 32).all (fun j =>
    decide (factoredBlock i j = fmul (blockScale i) (blockRow (blockIndex i) j)))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h i) j)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem field_operations (a b c : Fin 16) :
    fmul a.val b.val < 16 ∧
    fmul (fmul a.val b.val) c.val = fmul a.val (fmul b.val c.val) := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b => (finList 16).all (fun c =>
    decide (fmul a.val b.val < 16 ∧
      fmul (fmul a.val b.val) c.val = fmul a.val (fmul b.val c.val))))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h a) b) c)

private theorem scale_lt (i : Fin 32) : blockScale i < 16 := by
  have h : (finList 32).all (fun i => decide (blockScale i < 16)) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ h i)

private theorem blockRow_lt (k : Fin 8) (j : Fin 32) : blockRow k j < 16 := by
  have h : (finList 8).all (fun k => (finList 32).all (fun j => decide (blockRow k j < 16))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h k) j)

private theorem xorSum_lt {α : Type} (xs : List α) (g : α → Nat)
    (hg : ∀ x ∈ xs, g x < 16) : xorSum xs g < 16 := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih =>
    change g x ^^^ xorSum xs g < 2 ^ 4
    exact Nat.xor_lt_two_pow (hg x (List.Mem.head _)) (ih (fun y hy => hg y (List.Mem.tail _ hy)))

/-- The specialized matrix image factors through eight field coordinates. -/
theorem specialized_image_factor (c : Fin 32 → Fin 16) :
    ∃ z : Fin 8 → Fin 16, ∀ i,
      weightedApply (finList 32) factoredBlock (fun j => (c j).val) i =
        fmul (blockScale i) (z (blockIndex i)).val := by
  let t := fun k => xorSum (finList 32) (fun j => fmul (blockRow k j) (c j).val)
  have ht (k : Fin 8) : t k < 16 :=
    xorSum_lt _ _ (fun j _ => (field_operations ⟨blockRow k j, blockRow_lt k j⟩ (c j) 0).1)
  refine ⟨fun k => ⟨t k, ht k⟩, ?_⟩
  intro i
  unfold weightedApply
  simp only [t, fmul_sum_right, block_factor]
  apply xorSum_congr
  intro j _
  exact (field_operations ⟨blockScale i, scale_lt i⟩
    ⟨blockRow (blockIndex i) j, blockRow_lt _ _⟩ (c j)).2

private def fieldTuples : (n : Nat) → List (Fin n → Fin 16)
  | 0 => [Fin.elim0]
  | n + 1 => (finList 16).flatMap (fun x => (fieldTuples n).map (fun xs => Fin.cases x xs))

private theorem mem_fieldTuples {n : Nat} (f : Fin n → Fin 16) : f ∈ fieldTuples n := by
  induction n with
  | zero =>
    simp only [fieldTuples, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, mem_finList _, List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem length_fieldTuples (n : Nat) : (fieldTuples n).length = 16 ^ n := by
  have aux {α β : Type} (xs : List α) (ys : List β) {γ : Type} (f : α → β → γ) :
      (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [ih, Nat.add_mul, Nat.add_comm]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fieldTuples, aux, length_finList, ih, Nat.pow_succ, Nat.mul_comm]

/-- A concrete cover of size 16^8 for the specialized composite's image. -/
theorem specialized_image_cover (keys : List LinVec) (A : LinVec → LinVec → Nat)
    (hA : ∀ i j, pushForward keys A i j = factoredBlock i j) :
    ∃ cover : List (Fin 32 → Nat), cover.length = 16 ^ 8 ∧
      ∀ c : Fin 32 → Fin 16,
        pushVector keys (weightedApply keys A (pullVector (fun j => (c j).val))) ∈ cover := by
  let expand := fun (z : Fin 8 → Fin 16) (i : Fin 32) =>
    fmul (blockScale i) (z (blockIndex i)).val
  refine ⟨(fieldTuples 8).map expand, by rw [List.length_map, length_fieldTuples], ?_⟩
  intro c
  rw [pushForward_apply]
  have hfun : pushForward keys A = factoredBlock := by
    funext i j
    exact hA i j
  rw [hfun]
  obtain ⟨z, hz⟩ := specialized_image_factor c
  exact List.mem_map.mpr ⟨z, mem_fieldTuples z, funext (fun i => (hz i).symm)⟩

/-- The saturated exact list realizes the binary pencil and its specialized
    target through the very same direction-indexed adjacency construction. -/
theorem exact_saturated_adjacency (p : Program) (hv : ValidMatmul4x4 p) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    let keys := directions ws
    keys.length + 2 * ws.length = 120 →
    ∃ rows : List Row, rows.map (fun r => (r.u, r.v)) = ws ∧
      (∀ f i j, pushForward keys (adjacency (fun t => (charBit f t).toNat) rows) i j =
        (omegaMat4 (f16Mat f) i j).toNat) ∧
      (∀ i j, pushForward keys (adjacency weight rows) i j = factoredBlock i j) ∧
      (∀ f : Fin 16, 0 < f.val → (activeKeys charBit f keys (occurrences rows)).length = 32) ∧
      (∀ x ∈ keys,
        (∃ a : Fin 16, a ≠ 0 ∧ tags x (occurrences rows) = [a]) ∨
        (∃ a b : Fin 16, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ tags x (occurrences rows) = [a,b])) := by
  dsimp only
  intro hsat
  obtain ⟨rows, hm, hbinary, hweighted, hfull, hsize, htags⟩ := exact_saturated_rows p hv hsat
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  have hkeys : ∀ r ∈ rows, r.u ∈ directions ws ∧ r.v ∈ directions ws := by
    intro r hr
    have hp : (r.u, r.v) ∈ ws := by
      change rows.map (fun r => (r.u, r.v)) = ws at hm
      rw [← hm]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    exact operands_in_directions ws _ hp
  refine ⟨rows, hm, ?_, ?_, hsize, htags⟩
  · intro f i j
    rw [active_pushForward _ (directions_nodup ws) rows f (fun r hr _ => hkeys r hr),
      hbinary]
  · intro i j
    rw [pushForward_adjacency _ (directions_nodup ws) _ hkeys]
    exact hweighted i j

def nonzeroCharacters : List (Fin 16) :=
  (finList 16).filter (fun f => f != 0)

private theorem sumList_double {α : Type} (xs : List α) (f : α → Nat) :
    sumList (fun x => 2 * f x) xs = 2 * sumList f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    omega

/-- Sum the projection bound over all nonzero characters. The defect
    inequality is the sum of the component bounds, including inactive
    four- and six-cycles. -/
theorem products_le_35_of_rank_bounds (P D defect : Nat) (loss : Fin 16 → Nat)
    (hsat : D + 2 * P = 120)
    (hproj : ∀ f : Fin 16, f ≠ 0 → 56 + 2 * loss f ≤ D + defect)
    (hdefect : 30 * defect + 9 * D ≤ 18 * P + 4 * sumList loss nonzeroCharacters) :
    P ≤ 35 ∧ 85 ≤ P + D := by
  have hsum := sumList_le (fun f => 56 + 2 * loss f) (fun _ => D + defect)
    nonzeroCharacters (fun f hf => hproj f (by
      intro he
      subst f
      exact Bool.false_ne_true ((List.mem_filter.mp hf).2)))
  have hlen : nonzeroCharacters.length = 15 := by decide
  rw [sumList_add, sumList_const, sumList_double, sumList_const, hlen] at hsum
  omega

end Matmul4x4.Proofs.SaturationAdjacency
