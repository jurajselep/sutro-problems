import Matmul4x4.Proofs.SaturationAdjacency

namespace Matmul4x4.Proofs.SaturationProjection

open Algebra FourUse SpaceTime Pigeonhole CharacterCount CharacterRows PairSaturation SaturationAdjacency
open Matmul4x4.Spec

open Classical

private theorem bxor_interchange (a b c d : Bool) :
    bxor (bxor a b) (bxor c d) = bxor (bxor a c) (bxor b d) := by
  rw [bxor_assoc, ← bxor_assoc b, bxor_comm b c, bxor_assoc, ← bxor_assoc]

/-- Binary linear combination of a list indexed by its entries. -/
def linSum {α : Type} (xs : List α) (c : α → Bool) (v : α → LinVec) : LinVec :=
  xs.foldr (fun x acc => vAdd (vScale (c x) (v x)) acc) vZero

theorem linSum_span {α : Type} (xs : List α) (c : α → Bool) (v : α → LinVec)
    (gs : List LinVec) (h : ∀ x ∈ xs, InSpan linXorMod gs (v x)) :
    InSpan linXorMod gs (linSum xs c v) := by
  induction xs with
  | nil => exact inSpan_zero linXorMod gs
  | cons x xs ih =>
    exact inSpan_add linXorMod gs
      (inSpan_vScale _ _ (h x (List.Mem.head _))) (ih (fun y hy => h y (List.Mem.tail _ hy)))

private theorem linSum_congr {α : Type} (xs : List α) (a b : α → Bool) (v : α → LinVec)
    (h : ∀ x ∈ xs, a x = b x) : linSum xs a v = linSum xs b v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [linSum, List.foldr_cons] at *
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem linSum_eval {α : Type} (xs : List α) (c : α → Bool) (v : α → LinVec)
    (i : Fin 32) :
    linSum xs c v i = xs.foldr (fun x acc => bxor (c x && v x i) acc) false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bxor (c x && v x i) (linSum xs c v i) = _
    rw [ih]
    rfl

private theorem linSum_erase {α : Type} [DecidableEq α] (xs : List α)
    (c : α → Bool) (v : α → LinVec) (u : α) (hu : u ∈ xs) :
    linSum xs c v = vAdd (vScale (c u) (v u)) (linSum (xs.erase u) c v) := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    by_cases h : x = u
    · subst x
      simp [linSum]
    · have hu' := (List.mem_cons.mp hu).resolve_left (Ne.symm h)
      have he := ih hu'
      funext i
      simp only [List.erase_cons, beq_false_of_ne' h, Bool.false_eq_true, ↓reduceIte]
      change bxor (c x && v x i) (linSum xs c v i) =
        bxor (c u && v u i) (bxor (c x && v x i) (linSum (xs.erase u) c v i))
      rw [he]
      exact bxor_left_comm _ _ _

private theorem linSum_zeroPivot {α : Type} [DecidableEq α] (xs : List α)
    (c : α → Bool) (v : α → LinVec) (u : α)
    (hu : u ∈ xs) (hc : c u = true) (hz : linSum xs c v = vZero) :
    v u = linSum (xs.erase u) c v := by
  rw [linSum_erase xs c v u hu] at hz
  funext i
  have hi := congrFun hz i
  change bxor (c u && v u i) (linSum (xs.erase u) c v i) = false at hi
  rw [hc, Bool.true_and] at hi
  cases h₁ : v u i <;> cases h₂ : linSum (xs.erase u) c v i <;> simp_all [bxor]

/-- If a full-rank form factors through exactly 32 directions, their binary
    linear combination map has zero kernel on those directions. -/
theorem tight_directions_independent (xs : List LinVec) (hlen : xs.length = 32)
    (f : Fin 16) (hf : 0 < f.val)
    (coeff : Fin 32 → LinVec → Bool)
    (hform : ∀ i, linSum xs (coeff i) id = iota (omegaMat4 (f16Mat f)) i)
    (c : LinVec → Bool) (hz : linSum xs c id = vZero) :
    ∀ u ∈ xs, c u = false := by
  intro u hu
  cases hc : c u
  · rfl
  · have hd := linSum_zeroPivot xs c id u hu hc hz
    let gs := xs.erase u
    have hs : ∀ v ∈ xs, InSpan linXorMod gs v := by
      intro v hv
      by_cases he : v = u
      · subst v
        change u = linSum gs c id at hd
        rw [hd]
        exact linSum_span gs c id gs (fun w hw => inSpan_mem _ _ hw)
      · exact inSpan_mem _ _ (List.mem_erase_of_ne he |>.mpr hv)
    obtain ⟨_, hab, hba⟩ := f16Mat_invertible f hf
    have hr := invertible_mat4_imDim_32 hab hba gs (fun i =>
      hform i ▸ linSum_span xs (coeff i) id gs hs)
    have hl : gs.length = xs.length - 1 := List.length_erase_of_mem hu
    omega

private theorem linSum_changeCols {α : Type} (xs : List α) (a c : α → Bool)
    (v : α → LinVec) (u : LinVec) (i : Fin 32) :
    linSum xs a (fun x => vAdd (v x) (vScale (c x) u)) i =
      bxor (linSum xs a v i)
        (linSum xs a (fun x => vScale (c x) (fun _ => true)) i && u i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bxor (a x && bxor (v x i) (c x && u i))
          (linSum xs a (fun x => vAdd (v x) (vScale (c x) u)) i) =
      bxor (bxor (a x && v x i) (linSum xs a v i))
        (bxor (a x && (c x && true))
          (linSum xs a (fun x => vScale (c x) (fun _ => true)) i) && u i)
    rw [ih, and_bxor_distrib_left, bxor_and_distrib_right, Bool.and_true,
      Bool.and_assoc]
    exact bxor_interchange _ _ _ _

/-- The active adjacency has zero kernel, since a nonzero kernel vector would
    replace its image directions by at most 31 modified directions. -/
theorem tight_adjacency_nonsingular (xs : List LinVec) (hlen : xs.length = 32)
    (f : Fin 16) (hf : 0 < f.val)
    (a : Fin 32 → LinVec → Bool) (c : LinVec → Bool)
    (hform : ∀ i, linSum xs (a i) id = iota (omegaMat4 (f16Mat f)) i)
    (horth : ∀ i, linSum xs (a i) (fun v => fun _ => c v) = vZero) :
    ∀ u ∈ xs, c u = false := by
  intro u hu
  cases hc : c u
  · rfl
  · let tail := xs.erase u
    let g : LinVec → LinVec := fun v => vAdd v (vScale (c v) u)
    let gs := tail.map g
    have hs (i : Fin 32) : linSum xs (a i) id = linSum tail (a i) g := by
      have hrel := congrFun (horth i) (0 : Fin 32)
      rw [linSum_erase xs (a i) _ u hu] at hrel
      change bxor (a i u && c u) (linSum tail (a i) (fun v _ => c v) 0) = false at hrel
      rw [hc, Bool.and_true] at hrel
      have ha (j : Fin 32) : linSum tail (a i) (fun v _ => c v) j = a i u := by
        simp only [linSum_eval] at hrel ⊢
        revert hrel
        generalize tail.foldr (fun v acc => bxor (a i v && c v) acc) false = bit
        cases a i u <;> cases bit <;> simp [bxor]
      funext j
      rw [linSum_erase xs (a i) id u hu, linSum_changeCols]
      have he : (fun v : LinVec => vScale (c v) (fun _ => true)) =
          (fun v : LinVec => fun _ : Fin 32 => c v) := by
        funext v k
        exact Bool.and_true _
      rw [he, ha j]
      exact bxor_comm _ _
    obtain ⟨_, hab, hba⟩ := f16Mat_invertible f hf
    have hr := invertible_mat4_imDim_32 hab hba gs (fun i => by
      rw [← hform i, hs i]
      exact linSum_span tail (a i) g gs (fun x hx => inSpan_mem _ _ (List.mem_map_of_mem hx)))
    have hl : gs.length = xs.length - 1 := by
      simp only [gs, tail, List.length_map, List.length_erase_of_mem hu]
    omega

def parity {α : Type} (xs : List α) (g : α → Bool) : Bool :=
  xs.foldr (fun x acc => bxor (g x) acc) false

private theorem parity_congr {α : Type} (xs : List α) (g h : α → Bool)
    (he : ∀ x ∈ xs, g x = h x) : parity xs g = parity xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parity, List.foldr_cons] at *
    rw [he x (List.Mem.head _), ih (fun y hy => he y (List.Mem.tail _ hy))]

private theorem parity_zero {α : Type} (xs : List α) :
    parity xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (false_bxor _).trans ih

private theorem parity_add {α : Type} (xs : List α) (g h : α → Bool) :
    parity xs (fun x => bxor (g x) (h x)) = bxor (parity xs g) (parity xs h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bxor (bxor (g x) (h x)) (parity xs _) = bxor (bxor (g x) (parity xs g)) _
    rw [ih]
    exact bxor_interchange _ _ _ _

private theorem parity_scale {α : Type} (xs : List α) (b : Bool) (g : α → Bool) :
    parity xs (fun x => b && g x) = (b && parity xs g) := by
  cases b
  · exact parity_zero xs
  · rfl

private theorem parity_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Bool) :
    parity xs (fun x => parity ys (g x)) = parity ys (fun y => parity xs (fun x => g x y)) := by
  induction xs with
  | nil => exact (parity_zero ys).symm
  | cons x xs ih =>
    change bxor (parity ys (g x)) (parity xs _) =
      parity ys (fun y => bxor (g x y) (parity xs (fun a => g a y)))
    rw [ih, parity_add]

private theorem selected_factor (keys : List LinVec) (hnd : NoDup keys)
    (rows : List Row) (f : Fin 16)
    (hrows : ∀ r ∈ rows, charBit f r.tag = true → r.u ∈ keys ∧ r.v ∈ keys) :
    let A := fun u v => (adjacency (fun t => (charBit f t).toNat) rows u v).testBit 0
    ∀ i, linSum keys (fun v => parity keys (fun u => u i && A u v)) id =
      iota (selectedForm f rows) i := by
  dsimp only
  let A := fun u v => (adjacency (fun t => (charBit f t).toNat) rows u v).testBit 0
  intro i
  funext j
  have hp := congrArg (fun a : Nat => a.testBit 0) (active_pushForward keys hnd rows f hrows i j)
  rw [pushForward_bit] at hp
  have hb (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> decide
  rw [hb] at hp
  change parity keys (fun u => parity keys (fun v => (u i && v j) && A u v)) =
    iota (selectedForm f rows) i j at hp
  rw [linSum_eval, ← hp, parity_swap keys keys]
  change parity keys (fun v => parity keys (fun u => u i && A u v) && v j) =
    parity keys (fun v => parity keys (fun u => (u i && v j) && A u v))
  apply parity_congr
  intro v _
  rw [Bool.and_comm, ← parity_scale]
  apply parity_congr
  intro u _
  rw [← Bool.and_assoc, Bool.and_comm (v j)]

private theorem active_sublist {α : Type} [DecidableEq α] (f : Fin 16)
    (keys : List α) (occ : List (α × Fin 16)) :
    (activeKeys charBit f keys occ).Sublist keys := by
  induction keys generalizing occ with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    unfold activeKeys
    split
    · exact List.Sublist.cons_cons _ (ih _)
    · exact List.Sublist.cons _ (ih _)

private theorem noDup_sublist {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    NoDup ys → NoDup xs := by
  induction h with
  | slnil => intro _; trivial
  | cons x h ih => intro hn; exact ih hn.2
  | cons_cons x h ih => intro hn; exact ⟨fun hm => hn.1 (h.subset hm), ih hn.2⟩

/-- For maps with binary direction columns, independence survives scalar
    extension by testing each bit of the coefficient words separately.
    Consequently projection to inactive coordinates separates every fiber. -/
theorem inactive_projection_injective {xs keys : List LinVec}
    (hsub : xs.Sublist keys) (hnd : NoDup keys)
    (hind : ∀ c, linSum xs c id = vZero → ∀ u ∈ xs, c u = false)
    (c d : LinVec → Nat) (hU : pushVector keys c = pushVector keys d)
    (hJ : ∀ u ∈ keys, u ∉ xs → c u = d u) : ∀ u ∈ keys, c u = d u := by
  let z := fun u => c u ^^^ d u
  have hz (u : LinVec) (hu : u ∈ keys) (hn : u ∉ xs) : z u = 0 := by
    simp [z, hJ u hu hn]
  have hzero (i : Fin 32) : pushVector xs z i = 0 := by
    rw [← pushVector_sublist hsub hnd z hz, pushVector_add, hU, Nat.xor_self]
  intro u hu
  by_cases ha : u ∈ xs
  · apply Nat.eq_of_testBit_eq
    intro k
    have hlin : linSum xs (fun v => (z v).testBit k) id = vZero := by
      funext i
      rw [linSum_eval]
      simp only [id_eq]
      rw [← pushVector_bit, hzero]
      simp [vZero]
    have hb := hind _ hlin u ha
    simp only [z, Nat.testBit_xor] at hb
    cases hc : (c u).testBit k <;> cases hd : (d u).testBit k <;> simp_all
  · exact hJ u hu ha

/-- On the exact list, all active direction columns are independent and the
    binary selected adjacency on those columns has trivial kernel. -/
theorem exact_saturated_binary_rank (p : Program) (hv : ValidMatmul4x4 p) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    let keys := directions ws
    keys.length + 2 * ws.length = 120 →
    ∃ rows : List Row, rows.map (fun r => (r.u, r.v)) = ws ∧
      (∀ i j, pushForward keys (adjacency FieldSpecialization.weight rows) i j =
        FieldSpecialization.factoredBlock i j) ∧
      (∀ x ∈ keys,
        (∃ a : Fin 16, a ≠ 0 ∧ tags x (occurrences rows) = [a]) ∨
        (∃ a b : Fin 16, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ tags x (occurrences rows) = [a,b])) ∧
      ∀ f : Fin 16, 0 < f.val →
        let xs := activeKeys charBit f keys (occurrences rows)
        let A := fun u v => (adjacency (fun t => (charBit f t).toNat) rows u v).testBit 0
        xs.length = 32 ∧ xs.Sublist keys ∧
        (∀ c, linSum xs c id = vZero → ∀ u ∈ xs, c u = false) ∧
        (∀ c : LinVec → Bool, (∀ u ∈ xs, parity xs (fun v => A u v && c v) = false) →
          ∀ u ∈ xs, c u = false) ∧
        (∀ c d : LinVec → Nat, pushVector keys c = pushVector keys d →
          (∀ u ∈ keys, u ∉ xs → c u = d u) → ∀ u ∈ keys, c u = d u) := by
  dsimp only
  intro hsat
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  let keys := directions ws
  obtain ⟨rows, hm, hform, hweighted, _, hlength, htags⟩ := exact_saturated_rows p hv hsat
  have hkeys (r : Row) (hr : r ∈ rows) : r.u ∈ keys ∧ r.v ∈ keys := by
    apply operands_in_directions ws (r.u, r.v)
    change rows.map (fun r => (r.u, r.v)) = ws at hm
    rw [← hm]
    exact List.mem_map_of_mem hr
  refine ⟨rows, hm, ?_, htags, ?_⟩
  · intro i j
    rw [pushForward_adjacency _ (directions_nodup ws) _ hkeys]
    exact hweighted i j
  intro f hf
  let xs := activeKeys charBit f keys (occurrences rows)
  let A := fun u v => (adjacency (fun t => (charBit f t).toNat) rows u v).testBit 0
  have hsub : xs.Sublist keys := active_sublist f keys _
  have hends (r : Row) (hr : r ∈ rows) (hb : charBit f r.tag = true) :
      r.u ∈ xs ∧ r.v ∈ xs := by
    exact ⟨mem_activeKeys charBit f keys _ _ _ (hkeys r hr).1
      (List.mem_append_left _ (List.mem_map_of_mem hr)) hb,
      mem_activeKeys charBit f keys _ _ _ (hkeys r hr).2
      (List.mem_append_right _ (List.mem_map_of_mem hr)) hb⟩
  let a := fun (i : Fin 32) (v : LinVec) => parity xs (fun u => u i && A u v)
  have hfactor : ∀ i, linSum xs (a i) id = iota (omegaMat4 (f16Mat f)) i := by
    rw [← hform f]
    exact selected_factor xs (noDup_sublist hsub (directions_nodup ws)) rows f hends
  have hind := tight_directions_independent xs (hlength f hf) f hf a hfactor
  refine ⟨hlength f hf, hsub, hind, ?_, inactive_projection_injective hsub (directions_nodup ws) hind⟩
  intro c hc
  apply tight_adjacency_nonsingular xs (hlength f hf) f hf a c hfactor
  intro i
  funext j
  rw [linSum_eval]
  change parity xs (fun v => parity xs (fun u => u i && A u v) && c v) = false
  have h (v : LinVec) : (parity xs (fun u => u i && A u v) && c v) =
      parity xs (fun u => u i && (A u v && c v)) := by
    rw [Bool.and_comm _ (c v), ← parity_scale]
    apply parity_congr
    intro u _
    rw [← Bool.and_assoc (u i), Bool.and_comm _ (c v)]
  simp only [h, parity_swap xs xs (fun v u => u i && (A u v && c v)), parity_scale]
  rw [parity_congr xs _ (fun _ => false) (fun u hu => by rw [hc u hu, Bool.and_false])]
  exact parity_zero xs


noncomputable def inactiveSignature (keys active : List LinVec) (c : LinVec → Nat) : List Nat :=
  ((keys.filter fun u => decide (u ∉ active)).map c)

private theorem inactiveSignature_eq {keys active : List LinVec} {c d : LinVec → Nat}
    (h : inactiveSignature keys active c = inactiveSignature keys active d) :
    ∀ u ∈ keys, u ∉ active → c u = d u := by
  have aux (xs : List LinVec) (he : xs.map c = xs.map d) : ∀ u ∈ xs, c u = d u := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      obtain ⟨hv, ht⟩ := List.cons.inj he
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact ih ht u hu
  intro u hu hn
  exact aux _ h u (List.mem_filter.mpr ⟨hu, decide_eq_true hn⟩)

private theorem map_noDup_of_inj {α β : Type} (xs : List α) (hnd : NoDup xs)
    (f : α → β) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : NoDup (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))⟩
    intro hx
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
    have hyx := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) he
    exact hnd.1 (hyx ▸ hy)

/-- Count a list of inputs via a pair of output covers that jointly separates
    them. This is the finite-image form of the rank-loss argument. -/
theorem length_le_product_of_separating_covers {α β γ : Type}
    (xs : List α) (hnd : NoDup xs) (u : α → β) (j : α → γ)
    (out : List β) (proj : List γ) (fallback : β × γ)
    (hout : ∀ x ∈ xs, u x ∈ out) (hproj : ∀ x ∈ xs, j x ∈ proj)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, u a = u b → j a = j b → a = b) :
    xs.length ≤ out.length * proj.length := by
  let pairs := xs.map fun x => (u x, j x)
  let cover := out.flatMap fun y => proj.map fun t => (y, t)
  have hnp : NoDup pairs :=
    map_noDup_of_inj xs hnd _ (fun a ha b hb h => hinj a ha b hb
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hsub : ∀ a ∈ pairs, a ∈ cover := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact List.mem_flatMap.mpr ⟨u x, hout x hx, List.mem_map_of_mem (hproj x hx)⟩
  have hlenAux (ys : List β) : (ys.flatMap fun y => proj.map fun t => (y, t)).length =
      ys.length * proj.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hle := noDup_sublist_le fallback hnp hsub
  simpa only [pairs, cover, List.length_map, hlenAux out] using hle

/-- Multiplication by the direction matrix loses at most the size of a cover
    of the image on inactive coordinates. This applies to any duplicate-free
    list of weighted adjacency image vectors, including an image restricted
    to inputs from the transposed direction matrix. -/
theorem projection_image_bound (keys active : List LinVec)
    (hinj : ∀ c d : LinVec → Nat, pushVector keys c = pushVector keys d →
      (∀ u ∈ keys, u ∉ active → c u = d u) → ∀ u ∈ keys, c u = d u)
    (image : List (LinVec → Nat)) (hnd : NoDup image)
    (hnorm : ∀ c ∈ image, ∀ u ∉ keys, c u = 0)
    (out : List (Fin 32 → Nat)) (proj : List (List Nat))
    (hout : ∀ c ∈ image, pushVector keys c ∈ out)
    (hproj : ∀ c ∈ image, inactiveSignature keys active c ∈ proj) :
    image.length ≤ out.length * proj.length := by
  apply length_le_product_of_separating_covers image hnd
    (pushVector keys) (inactiveSignature keys active) out proj ((fun _ => 0), []) hout hproj
  intro c hc d hd hU hJ
  funext u
  by_cases hu : u ∈ keys
  · exact hinj c d hU (inactiveSignature_eq hJ) u hu
  · rw [hnorm c hc u hu, hnorm d hd u hu]


/-- Applying the same inactive projection to the full and restricted adjacency
    images gives the two-factor loss. The middle cardinality equality is
    supplied by rank invariance under transposition of the intermediate map. -/
theorem two_sided_projection_bound (keys active : List LinVec) (g t r : Nat)
    (hinj : ∀ c d : LinVec → Nat, pushVector keys c = pushVector keys d →
      (∀ u ∈ keys, u ∉ active → c u = d u) → ∀ u ∈ keys, c u = d u)
    (image restricted : List (LinVec → Nat))
    (middle target : List (Fin 32 → Nat)) (proj : List (List Nat))
    (himage : NoDup image) (hrestricted : NoDup restricted)
    (hsub : ∀ c ∈ restricted, c ∈ image)
    (hnorm : ∀ c ∈ image, ∀ u ∉ keys, c u = 0)
    (hmiddle : ∀ c ∈ image, pushVector keys c ∈ middle)
    (htarget : ∀ c ∈ restricted, pushVector keys c ∈ target)
    (hproj : ∀ c ∈ image, inactiveSignature keys active c ∈ proj)
    (hg : 16 ^ g ≤ image.length) (ht : target.length ≤ 16 ^ t)
    (hr : proj.length ≤ 16 ^ r) (htranspose : middle.length ≤ restricted.length) :
    g ≤ t + 2 * r := by
  have h₁ := projection_image_bound keys active hinj image himage hnorm middle proj hmiddle hproj
  have h₂ := projection_image_bound keys active hinj restricted hrestricted
    (fun c hc => hnorm c (hsub c hc)) target proj htarget
    (fun c hc => hproj c (hsub c hc))
  have h₃ := Nat.le_trans hg (Nat.le_trans h₁
    (Nat.mul_le_mul_right _ (Nat.le_trans htranspose h₂)))
  have h₄ := Nat.le_trans h₃ (Nat.mul_le_mul (Nat.mul_le_mul ht hr) hr)
  rw [← Nat.pow_add, ← Nat.pow_add] at h₄
  have h₅ := (Nat.pow_le_pow_iff_right (by decide : 1 < 16)).mp h₄
  omega

/-- The original four-cycle averaging argument at the scalar level. The
    projection losses count the nullities of entirely inactive rank-two blocks. -/
theorem sum_ge_84_of_rank_bounds (P D defect bad : Nat) (loss : Fin 16 → Nat)
    (hproj : ∀ f : Fin 16, f ≠ 0 → 56 + 2 * loss f ≤ D + defect)
    (hdefect : 3 * defect + D ≤ 2 * P + 2 * bad)
    (hinactive : 6 * bad ≤ sumList loss nonzeroCharacters) :
    84 ≤ P + D := by
  have hsum := sumList_le (fun f => 56 + 2 * loss f) (fun _ => D + defect)
    nonzeroCharacters (fun f hf => hproj f (by
      intro he
      subst f
      exact Bool.false_ne_true ((List.mem_filter.mp hf).2)))
  have hlen : nonzeroCharacters.length = 15 := by decide
  have hdouble (xs : List (Fin 16)) :
      sumList (fun f => 2 * loss f) xs = 2 * sumList loss xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [sumList_cons, ih]; omega
  rw [sumList_add, sumList_const, hdouble, sumList_const, hlen] at hsum
  omega


/-- The graph-side certificates still needed for an active character.
    Vectors are normalized outside the direction list. -/
structure WeightedGraphImages (keys active : List LinVec) (A : LinVec → LinVec → Nat)
    (rank allowance : Nat) where
  image : List (LinVec → Nat)
  restricted : List (LinVec → Nat)
  middle : List (Fin 32 → Nat)
  projected : List (List Nat)
  image_nodup : NoDup image
  restricted_nodup : NoDup restricted
  restricted_subset : ∀ c ∈ restricted, c ∈ image
  normalized : ∀ c ∈ image, ∀ u ∉ keys, c u = 0
  middle_cover : ∀ c ∈ image, pushVector keys c ∈ middle
  restricted_action : ∀ c ∈ restricted, ∃ v : Fin 32 → Fin 16,
    pushVector keys c =
      pushVector keys (weightedApply keys A (pullVector (fun j => (v j).val)))
  projected_cover : ∀ c ∈ image, inactiveSignature keys active c ∈ projected
  graph_rank : 16 ^ rank ≤ image.length
  inactive_dimension : projected.length ≤ 16 ^ allowance
  transpose_size : middle.length ≤ restricted.length

/-- Apply the original saturation cut as soon as the weighted graph image and
    component defect certificates are supplied for the exact tagged rows. -/
theorem exact_list_saturation_of_graph_images (p : Program) (hv : ValidMatmul4x4 p) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    let keys := directions ws
    let D := keys.length
    let P := ws.length
    D + 2 * P = 120 →
    (∀ rows : List Row, rows.map (fun r => (r.u, r.v)) = ws →
      (∀ f : Fin 16, 0 < f.val →
        let xs := activeKeys charBit f keys (occurrences rows)
        let A := fun u v => (adjacency (fun t => (charBit f t).toNat) rows u v).testBit 0
        ∀ c : LinVec → Bool, (∀ u ∈ xs, parity xs (fun v => A u v && c v) = false) →
          ∀ u ∈ xs, c u = false) →
      ∃ defect bad : Nat, ∃ loss : Fin 16 → Nat,
        3 * defect + D ≤ 2 * P + 2 * bad ∧ 6 * bad ≤ sumList loss nonzeroCharacters ∧
        ∀ f : Fin 16, 0 < f.val → 32 + loss f ≤ D ∧ defect ≤ D ∧
          Nonempty (WeightedGraphImages keys (activeKeys charBit f keys (occurrences rows))
            (adjacency FieldSpecialization.weight rows) (D - defect) (D - 32 - loss f))) →
    84 ≤ P + D := by
  dsimp only
  intro hsat hgraph
  obtain ⟨rows, hm, hw, _, hb⟩ := exact_saturated_binary_rank p hv hsat
  obtain ⟨defect, bad, loss, hd, hi, hcert⟩ :=
    hgraph rows hm (fun f hf => (hb f hf).2.2.2.1)
  obtain ⟨target, htarget, hcover⟩ := specialized_image_cover _ _ hw
  refine sum_ge_84_of_rank_bounds _ _ defect bad loss ?_ hd hi
  intro f hf
  have hfpos : 0 < f.val := Nat.pos_of_ne_zero (fun h => hf (Fin.ext h))
  obtain ⟨hD, hdef, ⟨cert⟩⟩ := hcert f hfpos
  have h := two_sided_projection_bound _ _ _ 8 _ (hb f hfpos).2.2.2.2
    cert.image cert.restricted cert.middle target cert.projected
    cert.image_nodup cert.restricted_nodup cert.restricted_subset cert.normalized cert.middle_cover
    (fun c hc => by
      obtain ⟨v, hv⟩ := cert.restricted_action c hc
      rw [hv]
      exact hcover v)
    cert.projected_cover cert.graph_rank (Nat.le_of_eq htarget)
    cert.inactive_dimension cert.transpose_size
  omega

end Matmul4x4.Proofs.SaturationProjection
