import Matmul4x4.Proofs.IsotropicRestriction
import Matmul4x4.Proofs.KoszulProduct

namespace Matmul4x4.Proofs.RestrictedKoszul
open Matmul4x4.Spec Pigeonhole Algebra IsotropicRestriction KoszulProduct

private theorem pull_scale (cols : Fin 32 → List (Fin 32)) (b : Bool) (q : QuadForm) :
    pull cols (qScale b q) = qScale b (pull cols q) := by
  cases b
  · exact pull_zero cols
  · have one (f : QuadForm) : qScale true f = f := by
      funext i j
      simp [qScale]
    simp only [one]

def restrictProduct (cols : Fin 32 → List (Fin 32)) (p : Product) : Product :=
  (p.1, pullLinear cols p.2.1, pullLinear cols p.2.2)

private theorem restrict_slice (cols : Fin 32 → List (Fin 32))
    (keep : Product → Bool) (products : List Product) (bit : Tag → Bool)
    (vanishes : ∀ p ∈ products, keep p = false →
      qScale (bit p.1) (pull cols (wedge p.2.1 p.2.2)) = qZero) :
    slice bit ((products.filter keep).map (restrictProduct cols)) =
      pull cols (slice bit products) := by
  induction products with
  | nil => exact (pull_zero cols).symm
  | cons p ps ih =>
    have ht := ih (fun q hq => vanishes q (List.Mem.tail _ hq))
    cases hk : keep p with
    | false =>
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, slice, List.foldr_cons, pull_add, pull_scale]
      rw [vanishes p (List.Mem.head _) hk]
      exact ht.trans ((quadXorMod.zero_add _).symm)
    | true =>
      simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons, slice, List.foldr_cons,
        restrictProduct, pull_add, pull_scale, pull_wedge]
      exact congrArg (qAdd _) ht

/-- A common input restriction can remove an occurrence from a three-slice
charge. An occurrence outside the counted set must be dark or isotropic. -/
theorem budget (cols : Fin 32 → List (Fin 32)) (products : List Product)
    (keep : Product → Bool)
    (h : ∀ p ∈ products, keep p = false → active p.1 = false ∨
      pull cols (wedge p.2.1 p.2.2) = qZero) :
    RowRankLe (ofSlices (pull cols (slice Tag.x products))
      (pull cols (slice Tag.y products)) (pull cols (slice Tag.z products)))
      (4 * ((products.filter keep).filter fun p => active p.1).length) := by
  have kills (bit : Tag → Bool) (dark : ∀ t, active t = false → bit t = false) :
      ∀ p ∈ products, keep p = false →
        qScale (bit p.1) (pull cols (wedge p.2.1 p.2.2)) = qZero := by
    intro p hp hk
    rcases h p hp hk with hd | hz
    · rw [dark p.1 hd]
      rfl
    · rw [hz]
      funext i j
      simp [qScale, qZero]
  have hx := restrict_slice cols keep products Tag.x
    (kills Tag.x (fun ⟨x,y,z⟩ hd => by cases x <;> cases y <;> cases z <;> first | rfl | contradiction))
  have hy := restrict_slice cols keep products Tag.y
    (kills Tag.y (fun ⟨x,y,z⟩ hd => by cases x <;> cases y <;> cases z <;> first | rfl | contradiction))
  have hz := restrict_slice cols keep products Tag.z
    (kills Tag.z (fun ⟨x,y,z⟩ hd => by cases x <;> cases y <;> cases z <;> first | rfl | contradiction))
  have hr := total_rank ((products.filter keep).map (restrictProduct cols))
  rw [total_eq_ofSlices, hx, hy, hz] at hr
  simpa [List.filter_map, restrictProduct, Function.comp_def] using hr

private def expand : List (LinVec × LinVec) → Nat → Nat → Nat → List Product
  | [], _, _, _ => []
  | (u,v) :: rest, x, y, z =>
    (⟨x % 2 == 1, y % 2 == 1, z % 2 == 1⟩, u, v) ::
      expand rest (x / 2) (y / 2) (z / 2)

private theorem expand_pairs (pairs : List (LinVec × LinVec)) (x y z : Nat) :
    (expand pairs x y z).map Prod.snd = pairs := by
  induction pairs generalizing x y z with
  | nil => rfl
  | cons p ps ih => simp [expand, ih]

private theorem expand_slice (bit : Tag → Bool) (select : Nat → Nat → Nat → Nat)
    (low : ∀ x y z, bit ⟨x % 2 == 1, y % 2 == 1, z % 2 == 1⟩ = (select x y z % 2 == 1))
    (rest : ∀ x y z, select (x / 2) (y / 2) (z / 2) = select x y z / 2)
    (pairs : List (LinVec × LinVec)) (x y z : Nat) :
    slice bit (expand pairs x y z) =
      comb quadXorMod (pairs.map (fun p => wedge p.1 p.2)) (select x y z) := by
  induction pairs generalizing x y z with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    simp only [expand, slice, List.foldr_cons, List.map_cons, comb, low]
    change qAdd (qScale _ _) (slice bit (expand ps (x/2) (y/2) (z/2))) = _
    rw [ih, rest]
    split
    · rename_i h
      funext i j
      simp [h, qScale, qAdd, quadXorMod]
    · rename_i h
      funext i j
      simp [h, qScale, qAdd, quadXorMod, false_bxor]

/-- Three target slices use one ordered list of exact physical products. -/
theorem program_slices (p : Program) (hv : ValidMatmul4x4 p) (x y z : QuadForm)
    (hx : InSpan quadXorMod cOutList x) (hy : InSpan quadXorMod cOutList y)
    (hz : InSpan quadXorMod cOutList z) :
    ∃ ps : List Product, ps.map Prod.snd =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      slice Tag.x ps = x ∧ slice Tag.y ps = y ∧ slice Tag.z ps = z := by
  obtain ⟨_, _, _, m, c, hr, hc⟩ := TierDecomp.unpack_valid p hv
  let pairs := FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  have hspan (q : QuadForm) (hq : InSpan quadXorMod cOutList q) :
      InSpan quadXorMod (pairs.map (fun w => wedge w.1 w.2)) q := by
    apply inSpan_mono quadXorMod cOutList _ hq
    intro form hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact ExactProducts.spans_outputs p hr hc _ _
  obtain ⟨a, _, ha⟩ := hspan x hx
  obtain ⟨b, _, hb⟩ := hspan y hy
  obtain ⟨d, _, hd⟩ := hspan z hz
  refine ⟨expand pairs a b d, expand_pairs pairs a b d, ?_, ?_, ?_⟩
  · exact (expand_slice Tag.x (fun x _ _ => x) (by intros; rfl) (by intros; rfl) pairs a b d).trans ha
  · exact (expand_slice Tag.y (fun _ y _ => y) (by intros; rfl) (by intros; rfl) pairs a b d).trans hb
  · exact (expand_slice Tag.z (fun _ _ z => z) (by intros; rfl) (by intros; rfl) pairs a b d).trans hd

/-- Embed the coordinate subspace supported on the first two inner indices. -/
def firstHalfColumns (i : Fin 32) : List (Fin 32) :=
  if firstHalf i then [i] else []

private theorem pull_firstHalf (q : QuadForm) (i j : Fin 32)
    (hi : firstHalf i = true) (hj : firstHalf j = true) :
    pull firstHalfColumns q i j = q i j := by
  simp [pull, firstHalfColumns, hi, hj, evaluate, bxor_false]

/-- At least eight active occurrences survive the first-half restriction of
the alternating pencil. All dropped occurrences must be dark or isotropic. -/
theorem alternating_needs_eight (ps : List Product) (keep : Product → Bool)
    (hx : slice Tag.x ps = omegaMask 18) (hy : slice Tag.y ps = omegaMask 260)
    (hz : slice Tag.z ps = omegaMask 576)
    (drop : ∀ p ∈ ps, keep p = false → active p.1 = false ∨
      pull firstHalfColumns (wedge p.2.1 p.2.2) = qZero) :
    8 ≤ ((ps.filter keep).filter fun p => active p.1).length := by
  have hu := budget firstHalfColumns ps keep drop
  rw [hx, hy, hz] at hu
  have agree : ∀ i r j s, firstHalf r = true → firstHalf s = true →
      ofSlices (pull firstHalfColumns (omegaMask 18)) (pull firstHalfColumns (omegaMask 260))
        (pull firstHalfColumns (omegaMask 576)) i r j s = alternatingTarget i r j s := by
    intro i r j s hr hs
    simp [alternatingTarget, ofSlices, pull_firstHalf _ _ _ hr hs]
  have hl := alternating_first_half_lower agree hu
  omega

end Matmul4x4.Proofs.RestrictedKoszul
