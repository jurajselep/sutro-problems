import Matmul4x4.Proofs.Algebra

namespace Matmul4x4.Proofs.KoszulProduct

open Algebra Pigeonhole

/-- Three exterior coordinates, each with a row of the polarized input matrix. -/
abbrev BlockVec := Fin 3 → LinVec

def blockXor : XorMod BlockVec where
  zero := fun _ => vZero
  add := fun x y i => vAdd (x i) (y i)
  add_zero x := by funext i j; exact bxor_false (x i j)
  zero_add x := by funext i j; exact false_bxor (x i j)
  add_comm x y := by funext i j; exact bxor_comm (x i j) (y i j)
  add_assoc x y z := by funext i j; exact bxor_assoc (x i j) (y i j) (z i j)
  add_self x := by funext i j; exact bxor_self (x i j)

def scale (b : Bool) (x : BlockVec) : BlockVec := fun i => vScale b (x i)

theorem span_scale {gs : List BlockVec} (b : Bool) {x : BlockVec}
    (hx : InSpan blockXor gs x) : InSpan blockXor gs (scale b x) := by
  cases b
  · exact inSpan_zero blockXor gs
  · have h : scale true x = x := by funext i j; rfl
    rw [h]
    exact hx

structure Tag where
  x : Bool
  y : Bool
  z : Bool

def active (t : Tag) : Bool := t.x || t.y || t.z

/-- In characteristic two, exterior multiplication by a vector has this
symmetric matrix in the input basis and the complementary-pair output basis. -/
def exterior (t : Tag) (i j : Fin 3) : Bool :=
  if i = j then false else if i = 0 then (if j = 1 then t.z else t.y)
  else if i = 1 then (if j = 0 then t.z else t.x)
  else if j = 0 then t.y else t.x

def first (t : Tag) : Fin 3 := if t.x then 1 else 0

def second (t : Tag) : Fin 3 := if t.x || t.y then 2 else 1

private theorem exterior_span (t : Tag) (i : Fin 3) :
    ∃ a b : Bool, ∀ j : Fin 3, exterior t i j =
      bxor (a && exterior t (first t) j) (b && exterior t (second t) j) := by
  rcases t with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;>
    cases i using Fin.cases <;> try decide
  all_goals
    rename_i i
    cases i using Fin.cases <;> try decide
    rename_i i
    cases i using Fin.cases <;> try decide
    exact Fin.elim0 (by assumption)

def lift (a : Fin 3 → Bool) (v : LinVec) : BlockVec := fun j => vScale (a j) v

abbrev BlockMatrix := Fin 3 → Fin 32 → BlockVec

def contribution (t : Tag) (u v : LinVec) : BlockMatrix :=
  fun i r => lift (exterior t i) (iota (wedge u v) r)

def RowRankLe (q : BlockMatrix) (d : Nat) : Prop :=
  ∃ gs : List BlockVec, gs.length ≤ d ∧ ∀ i r, InSpan blockXor gs (q i r)

theorem rowRankLe_add {a b : BlockMatrix} {m n : Nat}
    (ha : RowRankLe a m) (hb : RowRankLe b n) :
    RowRankLe (fun i r => blockXor.add (a i r) (b i r)) (m + n) := by
  obtain ⟨ga, hga, ha⟩ := ha
  obtain ⟨gb, hgb, hb⟩ := hb
  refine ⟨ga ++ gb, by simp only [List.length_append]; omega, ?_⟩
  intro i r
  apply inSpan_add
  · exact inSpan_mono blockXor ga
      (fun _ h => inSpan_mem blockXor _ (List.mem_append_left gb h)) (ha i r)
  · exact inSpan_mono blockXor gb
      (fun _ h => inSpan_mem blockXor _ (List.mem_append_right ga h)) (hb i r)

private theorem lift_exterior (t : Tag) (i : Fin 3) (w : LinVec) :
    ∀ {gs}, lift (exterior t (first t)) w ∈ gs →
      lift (exterior t (second t)) w ∈ gs →
      InSpan blockXor gs (lift (exterior t i) w) := by
  intro gs h₁ h₂
  obtain ⟨a, b, hab⟩ := exterior_span t i
  have heq : lift (exterior t i) w =
      blockXor.add (scale a (lift (exterior t (first t)) w))
        (scale b (lift (exterior t (second t)) w)) := by
    funext j s
    simp only [lift, blockXor, scale, vAdd, vScale]
    rw [hab j]
    generalize exterior t (first t) j = p
    generalize exterior t (second t) j = q
    generalize w s = c
    cases a <;> cases b <;> cases p <;> cases q <;> cases c <;> rfl
  rw [heq]
  exact inSpan_add blockXor gs (span_scale a (inSpan_mem blockXor gs h₁))
    (span_scale b (inSpan_mem blockXor gs h₂))

theorem contribution_rank (t : Tag) (u v : LinVec) :
    RowRankLe (contribution t u v) (4 * b2n (active t)) := by
  by_cases ht : active t = true
  · let a := exterior t (first t)
    let b := exterior t (second t)
    let gs := [lift a u, lift b u, lift a v, lift b v]
    refine ⟨gs, by simp [gs, ht], ?_⟩
    intro i r
    have hu : InSpan blockXor gs (lift (exterior t i) u) :=
      lift_exterior t i u (by simp [gs, a]) (by simp [gs, b])
    have hv : InSpan blockXor gs (lift (exterior t i) v) :=
      lift_exterior t i v (by simp [gs, a]) (by simp [gs, b])
    have heq : contribution t u v i r =
        blockXor.add (scale (u r) (lift (exterior t i) v))
          (scale (v r) (lift (exterior t i) u)) := by
      funext j s
      unfold contribution
      rw [iota_wedge]
      simp only [lift, blockXor, scale, vAdd, vScale]
      generalize exterior t i j = e
      cases e <;> cases u r <;> cases v r <;> cases u s <;> cases v s <;> rfl
    rw [heq]
    exact inSpan_add blockXor gs (span_scale (u r) hv) (span_scale (v r) hu)
  · have hzero : ∀ i r, contribution t u v i r = blockXor.zero := by
      rcases t with ⟨x, y, z⟩
      cases x <;> cases y <;> cases z <;> try contradiction
      intro i r
      funext j s
      simp [contribution, exterior, lift, vScale, blockXor, vZero]
    exact ⟨[], Nat.zero_le _, fun i r => hzero i r ▸ inSpan_zero blockXor []⟩

abbrev Product := Tag × LinVec × LinVec

def total : List Product → BlockMatrix
  | [] => fun _ _ => blockXor.zero
  | (t, u, v) :: rest => fun i r =>
      blockXor.add (contribution t u v i r) (total rest i r)

/-- A single rank bound couples the three output-character slices. -/
theorem total_rank (products : List Product) :
    RowRankLe (total products) (4 * (products.filter fun p => active p.1).length) := by
  induction products with
  | nil => exact ⟨[], Nat.le_refl _, fun _ _ => inSpan_zero blockXor []⟩
  | cons p ps ih =>
    rcases p with ⟨t, u, v⟩
    have h := rowRankLe_add (contribution_rank t u v) ih
    cases ht : active t <;> simpa [total, ht, Nat.mul_add, Nat.add_comm] using h


/-- Put the three polarized slices in the off-diagonal exterior blocks. -/
def ofSlices (a b c : QuadForm) : BlockMatrix :=
  fun i r j s =>
    if i = j then false else if i = 0 then (if j = 1 then c r s else b r s)
    else if i = 1 then (if j = 0 then c r s else a r s)
    else if j = 0 then b r s else a r s

def slice (bit : Tag → Bool) (products : List Product) : QuadForm :=
  products.foldr (fun (t, u, v) acc => qAdd (qScale (bit t) (wedge u v)) acc) qZero

private theorem ofSlices_add (a b c a' b' c' : QuadForm) :
    ofSlices (qAdd a a') (qAdd b b') (qAdd c c') =
      fun i r => blockXor.add (ofSlices a b c i r) (ofSlices a' b' c' i r) := by
  funext i r j s
  simp only [ofSlices, blockXor, vAdd]
  split <;> try rfl
  all_goals repeat' (split <;> try rfl)

private theorem contribution_eq (t : Tag) (u v : LinVec) :
    contribution t u v =
      ofSlices (qScale t.x (wedge u v)) (qScale t.y (wedge u v)) (qScale t.z (wedge u v)) := by
  funext i r j s
  simp only [contribution, exterior, lift, vScale, ofSlices, iota, qScale]
  split <;> try rfl
  all_goals repeat' (split <;> try rfl)

/-- The flattening is computed from the three ordinary tagged expansions
on the same product list. -/
theorem total_eq_ofSlices (products : List Product) :
    total products = ofSlices (slice Tag.x products) (slice Tag.y products) (slice Tag.z products) := by
  induction products with
  | nil =>
    funext i r j s
    simp [total, slice, ofSlices, blockXor, vZero, qZero]
  | cons p ps ih =>
    obtain ⟨t, u, v⟩ := p
    simp only [total, ih, contribution_eq, slice, List.foldr_cons, ofSlices_add]

def alternatingTarget : BlockMatrix :=
  ofSlices (omegaMask 18) (omegaMask 260) (omegaMask 576)

/-- Eight row indices per inner index and A/B orientation. -/
private def altRow (i : Nat) : Nat := nthDef 0 [0, 1, 2, 4, 5, 6, 9, 10] (i % 8)
private def altCol (i : Nat) : Nat := nthDef 0 [10, 6, 5, 9, 2, 1, 4, 0] (i % 8)

private def inputIndex (a : Bool) (k m : Nat) : Fin 32 :=
  Fin.ofNat 32 (if a then 4 * m + k else 16 + 4 * k + m)

private def targetRow (i : Nat) : BlockVec :=
  alternatingTarget (Fin.ofNat 3 (altRow i / 4))
    (inputIndex (i < 32) (i / 8 % 4) (altRow i % 4))

private def targetEntry (j : Nat) (v : BlockVec) : Bool :=
  v (Fin.ofNat 3 (altCol j / 4)) (inputIndex (32 ≤ j) (j / 8 % 4) (altCol j % 4))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem minor_all :
    (finList 64).all (fun i =>
      (finList 64).all (fun j => targetEntry j.val (targetRow i.val) == (i == j))) = true := by
  decide

/-- The alternating pencil contains a 64-by-64 permutation minor, with
columns ordered to match the selected rows. -/
theorem alternating_rank_lower {d : Nat} (h : RowRankLe alternatingTarget d) : 64 ≤ d := by
  obtain ⟨gs, hlen, hspan⟩ := h
  let vs := (finList 64).map (fun i => targetRow i.val)
  have hvlen : vs.length = 64 := by simp [vs, length_finList]
  have hp : vs.length ≤ gs.length := by
    apply pivots_le_length blockXor gs vs targetEntry
    · intro j
      rfl
    · intro j x y
      rfl
    · intro i j hi hj
      rw [hvlen] at hi hj
      have hminor := forall_fin_of_all _ minor_all ⟨i, hi⟩
      have hentry := forall_fin_of_all _ hminor ⟨j, hj⟩
      have hv : nthDef blockXor.zero vs i = targetRow i :=
        nthDef_finList_map blockXor.zero (fun f : Fin 64 => targetRow f.val) ⟨i, hi⟩
      rw [hv]
      exact beq_iff_eq.mp hentry
    · intro v hv
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
      exact hspan _ _
  omega

/-- Keep the A and B coordinates with inner matrix index zero or one. -/
def firstHalf (a : Fin 32) : Bool :=
  if a.val < 16 then a.val % 4 < 2 else (a.val - 16) / 4 < 2

private def halfIndex (i : Fin 32) : Fin 64 :=
  ⟨if i.val < 16 then i.val else i.val + 16, by split <;> omega⟩

private theorem halfIndex_injective (i j : Fin 32) (e : halfIndex i = halfIndex j) : i = j := by
  have eh := congrArg Fin.val e
  simp only [halfIndex] at eh
  apply Fin.ext
  split at eh <;> split at eh <;> omega

private theorem half_minor_inputs :
    ∀ i : Fin 32,
      firstHalf (inputIndex ((halfIndex i).val < 32) ((halfIndex i).val / 8 % 4)
        (altRow (halfIndex i).val % 4)) = true ∧
      firstHalf (inputIndex (32 ≤ (halfIndex i).val) ((halfIndex i).val / 8 % 4)
        (altCol (halfIndex i).val % 4)) = true := by
  decide

/-- The submatrix on the first two inner indices retains 32 independent rows. -/
theorem alternating_first_half_lower {q : BlockMatrix} {d : Nat}
    (agree : ∀ i r j s, firstHalf r = true → firstHalf s = true →
      q i r j s = alternatingTarget i r j s)
    (h : RowRankLe q d) : 32 ≤ d := by
  obtain ⟨gs, hlen, hspan⟩ := h
  let row : Fin 32 → BlockVec := fun k =>
    let i := (halfIndex k).val
    q (Fin.ofNat 3 (altRow i / 4)) (inputIndex (i < 32) (i / 8 % 4) (altRow i % 4))
  let entry : Nat → BlockVec → Bool := fun k => targetEntry (halfIndex (Fin.ofNat 32 k)).val
  let vs := (finList 32).map row
  have hvlen : vs.length = 32 := by simp [vs, length_finList]
  have hp : vs.length ≤ gs.length := by
    apply pivots_le_length blockXor gs vs entry
    · intro j
      rfl
    · intro j x y
      rfl
    · intro i j hi hj
      rw [hvlen] at hi hj
      let a : Fin 32 := ⟨i, hi⟩
      let b : Fin 32 := ⟨j, hj⟩
      have hb : Fin.ofNat 32 j = b := Fin.ext (Nat.mod_eq_of_lt hj)
      have he := beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ minor_all
        (halfIndex a)) (halfIndex b))
      have hv : nthDef blockXor.zero vs i = row a :=
        nthDef_finList_map blockXor.zero row a
      rw [hv]
      simp only [entry, hb, row, targetEntry]
      rw [agree _ _ _ _ (half_minor_inputs a).1 (half_minor_inputs b).2]
      change targetEntry (halfIndex b).val (targetRow (halfIndex a).val) = _
      rw [he]
      by_cases hij : i = j
      · have h : a = b := Fin.ext hij
        simp [h, hij]
      · have h : halfIndex a ≠ halfIndex b :=
          fun eq => hij (congrArg Fin.val (halfIndex_injective a b eq))
        have clear : (halfIndex a == halfIndex b) = false :=
          Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
        rw [clear]
        exact (beq_eq_false_iff_ne.mpr hij).symm
    · intro v hv
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
      exact hspan _ _
  omega

theorem alternating_needs_sixteen (products : List Product)
    (h : total products = alternatingTarget) :
    16 ≤ (products.filter fun p => active p.1).length := by
  have hu := total_rank products
  rw [h] at hu
  have hl := alternating_rank_lower hu
  omega

/-- When the three slices are already finalized, every suffix product has
zero tag on them. The rank charge then applies entirely to the prefix. -/
theorem alternating_needs_sixteen_in_prefix (prefixProducts suffixProducts : List Product)
    (hx : slice Tag.x (prefixProducts ++ suffixProducts) = omegaMask 18)
    (hy : slice Tag.y (prefixProducts ++ suffixProducts) = omegaMask 260)
    (hz : slice Tag.z (prefixProducts ++ suffixProducts) = omegaMask 576)
    (hd : ∀ p ∈ suffixProducts, active p.1 = false) :
    16 ≤ (prefixProducts.filter fun p => active p.1).length := by
  have he : total (prefixProducts ++ suffixProducts) = alternatingTarget := by
    rw [total_eq_ofSlices, hx, hy, hz]
    rfl
  have h := alternating_needs_sixteen (prefixProducts ++ suffixProducts) he
  have hempty := (List.filter_eq_nil_iff.mpr (fun p hp => by simp [hd p hp]) :
    suffixProducts.filter (fun p => active p.1) = [])
  simpa [List.filter_append, hempty] using h

end Matmul4x4.Proofs.KoszulProduct
