import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.SaturationPathRank

/-- Interior equations for the kernel of a weighted path. Weight `w i`
    joins vertices `i` and `i+1`. -/
def Interior (scale : Fin 16 → Fin 16 → Fin 16) (n : Nat)
    (w x : Nat → Fin 16) : Prop :=
  ∀ i, i + 2 < n → scale (w i) (x i) = scale (w (i + 1)) (x (i + 2))

section Kernel
variable (scale : Fin 16 → Fin 16 → Fin 16)
variable (cancel : ∀ a b c, a ≠ 0 → scale a b = scale a c → b = c)
include cancel

/-- Two initial coordinates determine a homogeneous solution along the
    whole path, or along a cycle after dropping its two closing equations. -/
theorem interior_agreement (n : Nat) (w x y : Nat → Fin 16)
    (hw : ∀ i, i + 1 < n → w i ≠ 0)
    (hx : Interior scale n w x) (hy : Interior scale n w y)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    ∀ i, i < n → x i = y i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      apply cancel (w (k+1)) _ _ (hw (k+1) (by omega))
      rw [← hx k hi, ← hy k hi, ih k (by omega) (by omega)]

/-- Nonzero weights make the homogeneous solution on an even path trivial.
    Starting from the two endpoint equations propagates zero along both
    parities, in opposite directions. -/
theorem even_path_kernel (n : Nat) (w x : Nat → Fin 16)
    (hn : 2 ≤ n) (heven : n % 2 = 0)
    (hw : ∀ i, i + 1 < n → w i ≠ 0)
    (hx : Interior scale n w x)
    (left : scale (w 0) (x 1) = scale (w 0) 0)
    (right : scale (w (n-2)) (x (n-2)) = scale (w (n-2)) 0)
    (zero : ∀ a, scale a 0 = 0) :
    ∀ i, i < n → x i = 0 := by
  have hodd : ∀ k, 2*k+1 < n → x (2*k+1) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact cancel _ _ _ (hw 0 (by omega)) left
    | succ k ih =>
      intro hk
      have h := hx (2*k+1) (by omega)
      have hi := ih (by omega)
      rw [hi, zero] at h
      have he : 2*(k+1)+1 = 2*k+1+2 := by omega
      rw [he]
      exact cancel _ _ _ (hw (2*k+1+1) (by omega)) (h.symm.trans (zero _).symm)
  have heven' : ∀ k, 2*k+2 ≤ n → x (n-2*k-2) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact cancel _ _ _ (hw (n-2) (by omega)) right
    | succ k ih =>
      intro hk
      let i := n-2*(k+1)-2
      have hi : i + 2 = n-2*k-2 := by dsimp [i]; omega
      have h := hx i (by omega)
      rw [hi, ih (by omega), zero] at h
      exact cancel _ _ _ (hw i (by omega)) (h.trans (zero _).symm)
  intro i hi
  by_cases h : i % 2 = 0
  · have hk := heven' ((n-i-2)/2) (by omega)
    have he : n-2*((n-i-2)/2)-2 = i := by omega
    rwa [he] at hk
  · have hk := hodd (i/2) (by omega)
    have he : 2*(i/2)+1 = i := by omega
    rwa [he] at hk

end Kernel

open Pigeonhole

/-- Shift and reduce in the polynomial basis of GF(2)[X]/(X^4+X+1). -/
private def xtime (a : Nat) : Nat :=
  (2 * a) ^^^ (if a.testBit 3 then 19 else 0)

private def fmul (a b : Nat) : Nat :=
  (if b.testBit 0 then a else 0) ^^^
  (if b.testBit 1 then xtime a else 0) ^^^
  (if b.testBit 2 then xtime (xtime a) else 0) ^^^
  (if b.testBit 3 then xtime (xtime (xtime a)) else 0)


def addWord (a b : Fin 16) : Fin 16 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt⟩

set_option maxRecDepth 32768 in
private theorem fmul_properties (a b c : Fin 16) :
    fmul a.val b.val < 16 ∧
    (a ≠ 0 → fmul a.val b.val = fmul a.val c.val → b = c) ∧
    fmul a.val (addWord b c).val = fmul a.val b.val ^^^ fmul a.val c.val := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun c => decide (fmul a.val b.val < 16 ∧
      (a ≠ 0 → fmul a.val b.val = fmul a.val c.val → b = c) ∧
      fmul a.val (addWord b c).val = fmul a.val b.val ^^^ fmul a.val c.val)))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h a) b) c)

def scaleWord (a b : Fin 16) : Fin 16 :=
  ⟨fmul a.val b.val, (fmul_properties a b 0).1⟩

private theorem scale_cancel (a b c : Fin 16) (ha : a ≠ 0)
    (h : scaleWord a b = scaleWord a c) : b = c :=
  (fmul_properties a b c).2.1 ha (congrArg Fin.val h)

private theorem scale_add (a b c : Fin 16) :
    scaleWord a (addWord b c) = addWord (scaleWord a b) (scaleWord a c) :=
  Fin.ext (fmul_properties a b c).2.2

private theorem scale_zero (a : Fin 16) : scaleWord a 0 = 0 := by
  apply Fin.ext
  change fmul a.val 0 = 0
  simp [fmul]

private theorem add_zero (a : Fin 16) : addWord a 0 = a :=
  Fin.ext (Nat.xor_zero _)

private theorem zero_add (a : Fin 16) : addWord 0 a = a :=
  Fin.ext (Nat.zero_xor _)

private theorem add_eq_zero_iff (a b : Fin 16) : addWord a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg Fin.val h
    change a.val ^^^ b.val = 0 at hn
    apply Fin.ext
    calc
      a.val = (a.val ^^^ b.val) ^^^ b.val := by simp [Nat.xor_assoc]
      _ = b.val := by simp [hn]
  · rintro rfl
    exact Fin.ext (Nat.xor_self _)

private theorem add_interchange (a b c d : Fin 16) :
    addWord (addWord a b) (addWord c d) = addWord (addWord a c) (addWord b d) := by
  apply Fin.ext
  change (a.val ^^^ b.val) ^^^ (c.val ^^^ d.val) = (a.val ^^^ c.val) ^^^ (b.val ^^^ d.val)
  ac_rfl

/-- Weighted path action, with missing endpoint neighbors omitted. -/
def pathApply (n : Nat) (w x : Nat → Fin 16) (i : Nat) : Fin 16 :=
  addWord (if 0 < i then scaleWord (w (i-1)) (x (i-1)) else 0)
    (if i + 1 < n then scaleWord (w i) (x (i+1)) else 0)

private theorem path_add (n : Nat) (w x y : Nat → Fin 16) (i : Nat) :
    pathApply n w (fun j => addWord (x j) (y j)) i =
      addWord (pathApply n w x i) (pathApply n w y i) := by
  simp only [pathApply, scale_add]
  split <;> split <;> simp [add_zero, zero_add, add_interchange]

/-- Every even weighted path with nonzero edges has full column rank over
    the same GF(16) that specializes the exact-product list. -/
theorem even_path_injective (n : Nat) (w x y : Nat → Fin 16)
    (hn : 2 ≤ n) (heven : n % 2 = 0) (hw : ∀ i, i+1<n → w i ≠ 0)
    (h : ∀ i, i < n → pathApply n w x i = pathApply n w y i) :
    ∀ i, i < n → x i = y i := by
  let z := fun i => addWord (x i) (y i)
  have hz (i : Nat) (hi : i < n) : pathApply n w z i = 0 := by
    rw [path_add, h i hi, add_eq_zero_iff]
  have hl : scaleWord (w 0) (z 1) = scaleWord (w 0) 0 := by
    simpa [pathApply, show 1 < n by omega, zero_add, scale_zero] using hz 0 (by omega)
  have hr : scaleWord (w (n-2)) (z (n-2)) = scaleWord (w (n-2)) 0 := by
    have hh := hz (n-1) (by omega)
    rwa [pathApply, ite_eq_left (by omega), ite_eq_right (by omega), add_zero,
      show n-1-1 = n-2 by omega, ← scale_zero (w (n-2))] at hh
  have hinterior : Interior scaleWord n w z := by
    intro i hi
    have hh := hz (i+1) (by omega)
    rwa [pathApply, ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel, add_eq_zero_iff] at hh
  intro i hi
  exact (add_eq_zero_iff _ _).mp
    (even_path_kernel scaleWord scale_cancel n w z hn heven hw hinterior hl hr scale_zero i hi)

/-- Weighted cycle action on the same vertex indexing as `pathApply`. -/
def cycleApply (n : Nat) (w x : Nat → Fin 16) (i : Nat) : Fin 16 :=
  addWord (if 0 < i then scaleWord (w (i-1)) (x (i-1))
    else scaleWord (w (n-1)) (x (n-1)))
    (if i + 1 < n then scaleWord (w i) (x (i+1))
    else scaleWord (w i) (x 0))

private theorem cycle_restrict (n m : Nat) (w x : Nat → Fin 16) (hm : m < n)
    (hx : ∀ i, m ≤ i → x i = 0) (i : Nat) (hi : i < m) :
    cycleApply n w x i = pathApply m w x i := by
  simp only [cycleApply, pathApply, ite_eq_left (show i+1<n by omega)]
  have hl : (if 0 < i then scaleWord (w (i-1)) (x (i-1))
      else scaleWord (w (n-1)) (x (n-1))) =
      if 0 < i then scaleWord (w (i-1)) (x (i-1)) else 0 := by
    split <;> simp_all [hx (n-1) (by omega), scale_zero]
  rw [hl]
  by_cases hr : i + 1 < m
  · simp [hr]
  · simp [hr, hx (i+1) (by omega), scale_zero]

/-- A cycle contains an injective principal block on any proper even
    initial interval. Use n-1 coordinates for odd n and n-2 for even n. -/
theorem cycle_principal_injective (n m : Nat) (w x y : Nat → Fin 16)
    (hm : m < n) (hn : 2 ≤ m) (he : m % 2 = 0)
    (hw : ∀ i, i+1<n → w i ≠ 0)
    (hx : ∀ i, m ≤ i → x i = 0) (hy : ∀ i, m ≤ i → y i = 0)
    (h : ∀ i, i < m → cycleApply n w x i = cycleApply n w y i) :
    ∀ i, i < m → x i = y i := by
  apply even_path_injective m w x y hn he (fun i hi => hw i (by omega))
  intro i hi
  rw [← cycle_restrict n m w x hm hx i hi, ← cycle_restrict n m w y hm hy i hi]
  exact h i hi

set_option maxRecDepth 32768 in
private theorem scale_assoc (a b c : Fin 16) :
    scaleWord a (scaleWord b c) = scaleWord (scaleWord a b) c := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun c => decide
      (scaleWord a (scaleWord b c) = scaleWord (scaleWord a b) c)))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h a) b) c)

private theorem add_comm (a b : Fin 16) : addWord a b = addWord b a :=
  Fin.ext (Nat.xor_comm _ _)

/-- If opposite rows of the four-cycle are proportional, two coordinates
    parametrize the whole component image, including its full inactive projection. -/
theorem four_cycle_image (w x : Nat → Fin 16) (r s : Fin 16)
    (h₁ : scaleWord r (w 0) = w 1) (h₂ : scaleWord r (w 3) = w 2)
    (h₃ : scaleWord s (w 0) = w 3) (h₄ : scaleWord s (w 1) = w 2) :
    cycleApply 4 w x 2 = scaleWord r (cycleApply 4 w x 0) ∧
    cycleApply 4 w x 3 = scaleWord s (cycleApply 4 w x 1) := by
  constructor
  · change addWord (scaleWord (w 1) (x 1)) (scaleWord (w 2) (x 3)) =
      scaleWord r (addWord (scaleWord (w 3) (x 3)) (scaleWord (w 0) (x 1)))
    rw [scale_add, scale_assoc, scale_assoc, h₁, h₂, add_comm]
  · change addWord (scaleWord (w 2) (x 2)) (scaleWord (w 3) (x 0)) =
      scaleWord s (addWord (scaleWord (w 0) (x 0)) (scaleWord (w 1) (x 2)))
    rw [scale_add, scale_assoc, scale_assoc, h₃, h₄, add_comm]

private theorem scale_comm (a b : Fin 16) : scaleWord a b = scaleWord b a := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (scaleWord a b = scaleWord b a))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h a) b)

private theorem scale_surj (a b : Fin 16) (ha : a ≠ 0) :
    ∃ r : Fin 16, scaleWord a r = b := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (a ≠ 0 → (finList 16).any (fun r => decide (scaleWord a r = b)) = true))) =
      true := by decide
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp
    (of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ h a) b) ha)
  exact ⟨r, of_decide_eq_true hr⟩

private theorem opposite_ratio (a b c d : Fin 16) (ha : a ≠ 0)
    (h : scaleWord a c = scaleWord b d) :
    ∃ r, scaleWord r a = b ∧ scaleWord r d = c := by
  obtain ⟨r, hr⟩ := scale_surj a b ha
  have hra : scaleWord r a = b := (scale_comm _ _).trans hr
  refine ⟨r, hra, scale_cancel a _ _ ha ?_⟩
  rw [scale_assoc, hr, h]

/-- Under the vanishing matching determinant, the two parameters of the
    inactive four-cycle image depend only on its first two coordinates. -/
theorem four_cycle_singular_image (w : Nat → Fin 16) (hw : w 0 ≠ 0)
    (h : scaleWord (w 0) (w 2) = scaleWord (w 1) (w 3)) :
    ∃ r s : Fin 16, ∀ x,
      cycleApply 4 w x 2 = scaleWord r (cycleApply 4 w x 0) ∧
      cycleApply 4 w x 3 = scaleWord s (cycleApply 4 w x 1) := by
  obtain ⟨r, hr₁, hr₂⟩ := opposite_ratio _ _ _ _ hw h
  obtain ⟨s, hs₁, hs₂⟩ := opposite_ratio _ _ _ _ hw (h.trans (scale_comm _ _))
  exact ⟨r, s, fun x => four_cycle_image w x r s hr₁ hr₂ hs₁ hs₂⟩

private theorem two_by_two_kernel (a b c d v z : Fin 16) (ha : a ≠ 0)
    (hdet : scaleWord a c ≠ scaleWord b d)
    (hleft : scaleWord a v = scaleWord d z)
    (hright : scaleWord b v = scaleWord c z) : v = 0 ∧ z = 0 := by
  have hz : scaleWord (scaleWord a c) z = scaleWord (scaleWord b d) z := by
    rw [← scale_assoc, ← hright, scale_assoc, scale_comm a b, ← scale_assoc,
      hleft, scale_assoc]
  have hz0 : z = 0 := by
    by_cases h : z = 0
    · exact h
    · exfalso
      rw [scale_comm _ z, scale_comm _ z] at hz
      exact hdet (scale_cancel z _ _ h hz)
  exact ⟨scale_cancel a _ _ ha (by rw [hleft, hz0, scale_zero, scale_zero]), hz0⟩

private theorem cycle_add (n : Nat) (w x y : Nat → Fin 16) (i : Nat) :
    cycleApply n w (fun j => addWord (x j) (y j)) i =
      addWord (cycleApply n w x i) (cycleApply n w y i) := by
  simp only [cycleApply, scale_add]
  split <;> split <;> exact add_interchange _ _ _ _

/-- A four-cycle with distinct products of opposite edge weights is injective. -/
theorem four_cycle_nonsingular (w x y : Nat → Fin 16) (ha : w 0 ≠ 0)
    (hdet : scaleWord (w 0) (w 2) ≠ scaleWord (w 1) (w 3))
    (h : ∀ i, i < 4 → cycleApply 4 w x i = cycleApply 4 w y i) :
    ∀ i, i < 4 → x i = y i := by
  let z := fun i => addWord (x i) (y i)
  have hz (i : Nat) (hi : i < 4) : cycleApply 4 w z i = 0 := by
    rw [cycle_add, h i hi, add_eq_zero_iff]
  have h₀ := (add_eq_zero_iff _ _).mp (hz 0 (by decide))
  have h₁ := (add_eq_zero_iff _ _).mp (hz 1 (by decide))
  have h₂ := (add_eq_zero_iff _ _).mp (hz 2 (by decide))
  have h₃ := (add_eq_zero_iff _ _).mp (hz 3 (by decide))
  have h13 : z 1 = 0 ∧ z 3 = 0 :=
    two_by_two_kernel _ _ _ _ _ _ ha hdet h₀.symm h₂
  have h02 : z 0 = 0 ∧ z 2 = 0 :=
    two_by_two_kernel _ _ _ _ _ _ ha (fun he => hdet (he.trans (scale_comm _ _))) h₁ h₃.symm
  intro i hi
  apply (add_eq_zero_iff _ _).mp
  change z i = 0
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · exact h02.1
  · exact h13.1
  · exact h02.2
  · exact h13.2

/-- A selected path of odd order is singular. The kernel vector is the
    indicator of alternate vertices, beginning with the first endpoint. -/
theorem odd_binary_path_singular (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    ∃ x : Nat → Fin 16, x 0 = 1 ∧ ∀ i, i < n → pathApply n (fun _ => 1) x i = 0 := by
  let x : Nat → Fin 16 := fun i => if i % 2 = 0 then 1 else 0
  have hone (a : Fin 16) : scaleWord 1 a = a := by
    have ht : (finList 16).all (fun a => decide (scaleWord 1 a = a)) = true := by decide
    exact of_decide_eq_true (forall_fin_of_all _ ht a)
  refine ⟨x, rfl, ?_⟩
  intro i hi
  unfold pathApply
  simp only [hone]
  apply (add_eq_zero_iff _ _).mpr
  by_cases hp : 0 < i
  · rw [ite_eq_left hp]
    by_cases hq : i + 1 < n
    · rw [ite_eq_left hq]
      have he : (i-1) % 2 = (i+1) % 2 := by omega
      simp only [x, he]
    · rw [ite_eq_right hq]
      have he : (i-1) % 2 ≠ 0 := by omega
      simp [x, he]
  · have he : i = 0 := by omega
    subst i
    simp [x, show 1 < n by omega]

/-- Combining the component defect budget with all 15 inactive-coordinate
    bounds retains the bad four-cycle count in the final inequality. -/
theorem sum_bound_with_bad_cycles {α : Type} (characters : List α)
    (P D rank bad : Nat) (inactiveBad : α → Nat)
    (hlen : characters.length = 15)
    (hbudget : 4*D ≤ 3*rank + 2*P + 2*bad)
    (htotal : sumList inactiveBad characters = 3*bad)
    (hprojection : ∀ f ∈ characters, rank + 4*inactiveBad f + 56 ≤ 2*D) :
    420 + bad ≤ 5*(P+D) := by
  have hs := sumList_le (fun f => rank + 4*inactiveBad f + 56)
    (fun _ => 2*D) characters hprojection
  have hscale (xs : List α) :
      sumList (fun f => 4*inactiveBad f) xs = 4*sumList inactiveBad xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [sumList_cons, ih]; omega
  rw [sumList_add, sumList_add, sumList_const, sumList_const, sumList_const,
    hscale, htotal, hlen] at hs
  omega

/-- A wholly inactive singular four-cycle therefore needs a cover of only
    256 signatures for its four projected coordinates. -/
theorem four_cycle_inactive_cover (w : Nat → Fin 16) (hw : w 0 ≠ 0)
    (h : scaleWord (w 0) (w 2) = scaleWord (w 1) (w 3)) :
    ∃ cover : List (Fin 16 × Fin 16 × Fin 16 × Fin 16), cover.length = 256 ∧
      ∀ x, (cycleApply 4 w x 0, cycleApply 4 w x 1,
        cycleApply 4 w x 2, cycleApply 4 w x 3) ∈ cover := by
  obtain ⟨r, s, hrs⟩ := four_cycle_singular_image w hw h
  let row := fun a : Fin 16 =>
    (finList 16).map (fun b => (a, b, scaleWord r a, scaleWord s b))
  let cover := (finList 16).flatMap row
  have hlen (xs : List (Fin 16)) : (xs.flatMap row).length = xs.length * 16 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [row, length_finList, ih, Nat.add_mul, Nat.add_comm]
  refine ⟨cover, by rw [hlen, length_finList], ?_⟩
  intro x
  rw [(hrs x).1, (hrs x).2]
  exact List.mem_flatMap.mpr ⟨_, mem_finList _, List.mem_map_of_mem (mem_finList _)⟩

end Matmul4x4.Proofs.SaturationPathRank
