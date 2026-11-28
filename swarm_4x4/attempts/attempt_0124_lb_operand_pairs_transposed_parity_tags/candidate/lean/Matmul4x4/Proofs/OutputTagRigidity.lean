import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.OutputTagRigidity

abbrev Point := Fin 15

def word (x : Point) : Nat := x.val + 1

/-- Interpret the four-bit XOR of two distinct nonzero vectors as a point. -/
def pointXor (x y : Point) : Point := ⟨((word x ^^^ word y)-1)%15, Nat.mod_lt _ (by decide)⟩

/-- A permutation preserving sums of distinct nonzero vectors extends by zero
to an invertible linear map of the four-dimensional binary vector space. -/
def IsGL (g : Point → Point) : Prop :=
  (∀ x y, g x = g y → x = y) ∧
    ∀ x y, x ≠ y → g (pointXor x y) = pointXor (g x) (g y)

private instance (g : Point → Point) : Decidable (IsGL g) := by unfold IsGL; infer_instance

private theorem compose {f g : Point → Point} (hf : IsGL f) (hg : IsGL g) :
    IsGL (fun x => f (g x)) := by
  refine ⟨fun x y h => hg.1 x y (hf.1 _ _ h), ?_⟩
  intro x y h
  change f (g (pointXor x y)) = pointXor (f (g x)) (f (g y))
  rw [hg.2 x y h, hf.2 (g x) (g y) (fun hh => h (hg.1 _ _ hh))]

def sign (a v : Point) : Int :=
  let x := word a &&& word v
  if (x%2 + x/2%2 + x/4%2 + x/8%2)%2 = 0 then 1 else -1

def total (f : Point → Int) : Int := ((List.finRange 15).map f).sum

def weighted (W : Point → Point → Int) (g : Point → Point) : Int :=
  total (fun a => total (fun b => W a b * sign a (g b)))

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def centers : Array (Array Nat) := #[
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    #[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14],
    #[2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12],
    #[3, 1, 5, 0, 4, 2, 6, 7, 11, 9, 13, 8, 12, 10, 14],
    #[4, 1, 6, 3, 0, 5, 2, 7, 12, 9, 14, 11, 8, 13, 10],
    #[5, 4, 2, 3, 1, 0, 6, 7, 13, 12, 10, 11, 9, 8, 14],
    #[6, 1, 4, 3, 2, 5, 0, 7, 14, 9, 12, 11, 10, 13, 8],
    #[7, 1, 9, 3, 11, 5, 13, 0, 8, 2, 10, 4, 12, 6, 14],
    #[8, 1, 10, 3, 12, 5, 14, 7, 0, 9, 2, 11, 4, 13, 6],
    #[9, 8, 2, 3, 13, 12, 6, 7, 1, 0, 10, 11, 5, 4, 14],
    #[10, 1, 8, 3, 14, 5, 12, 7, 2, 9, 0, 11, 6, 13, 4],
    #[11, 1, 13, 8, 4, 10, 6, 7, 3, 9, 5, 0, 12, 2, 14],
    #[12, 1, 14, 3, 8, 5, 10, 7, 4, 9, 6, 11, 0, 13, 2],
    #[13, 12, 2, 3, 9, 8, 6, 7, 5, 4, 10, 11, 1, 0, 14],
    #[14, 1, 12, 3, 10, 5, 8, 7, 6, 9, 4, 11, 2, 13, 0]]
private def stabilizers : Array (Array Nat) := #[
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    #[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
    #[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 12, 11, 14, 13],
    #[0, 2, 1, 4, 3, 5, 6, 7, 8, 10, 9, 12, 11, 13, 14],
    #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 12, 11, 14, 13],
    #[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 12, 11, 13, 14],
    #[0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 11, 12, 13, 14],
    #[0, 2, 1, 4, 3, 5, 6, 8, 7, 9, 10, 11, 12, 14, 13],
    #[0, 3, 4, 7, 8, 11, 12, 5, 6, 1, 2, 13, 14, 9, 10],
    #[0, 4, 3, 7, 8, 12, 11, 5, 6, 2, 1, 13, 14, 10, 9],
    #[0, 3, 4, 8, 7, 12, 11, 5, 6, 1, 2, 14, 13, 10, 9],
    #[0, 4, 3, 8, 7, 11, 12, 5, 6, 2, 1, 14, 13, 9, 10],
    #[0, 3, 4, 7, 8, 11, 12, 6, 5, 2, 1, 14, 13, 10, 9],
    #[0, 4, 3, 7, 8, 12, 11, 6, 5, 1, 2, 14, 13, 9, 10],
    #[0, 3, 4, 8, 7, 12, 11, 6, 5, 2, 1, 13, 14, 9, 10],
    #[0, 4, 3, 8, 7, 11, 12, 6, 5, 1, 2, 13, 14, 10, 9],
    #[0, 7, 8, 5, 6, 13, 14, 11, 12, 3, 4, 9, 10, 1, 2],
    #[0, 8, 7, 5, 6, 14, 13, 11, 12, 4, 3, 9, 10, 2, 1],
    #[0, 7, 8, 6, 5, 14, 13, 11, 12, 3, 4, 10, 9, 2, 1],
    #[0, 8, 7, 6, 5, 13, 14, 11, 12, 4, 3, 10, 9, 1, 2],
    #[0, 7, 8, 5, 6, 13, 14, 12, 11, 4, 3, 10, 9, 2, 1],
    #[0, 8, 7, 5, 6, 14, 13, 12, 11, 3, 4, 10, 9, 1, 2],
    #[0, 7, 8, 6, 5, 14, 13, 12, 11, 4, 3, 9, 10, 1, 2],
    #[0, 8, 7, 6, 5, 13, 14, 12, 11, 3, 4, 9, 10, 2, 1],
    #[0, 5, 6, 11, 12, 9, 10, 13, 14, 7, 8, 1, 2, 3, 4],
    #[0, 6, 5, 11, 12, 10, 9, 13, 14, 8, 7, 1, 2, 4, 3],
    #[0, 5, 6, 12, 11, 10, 9, 13, 14, 7, 8, 2, 1, 4, 3],
    #[0, 6, 5, 12, 11, 9, 10, 13, 14, 8, 7, 2, 1, 3, 4],
    #[0, 5, 6, 11, 12, 9, 10, 14, 13, 8, 7, 2, 1, 4, 3],
    #[0, 6, 5, 11, 12, 10, 9, 14, 13, 7, 8, 2, 1, 3, 4],
    #[0, 5, 6, 12, 11, 10, 9, 14, 13, 8, 7, 1, 2, 3, 4],
    #[0, 6, 5, 12, 11, 9, 10, 14, 13, 7, 8, 1, 2, 4, 3],
    #[0, 11, 12, 13, 14, 1, 2, 9, 10, 5, 6, 3, 4, 7, 8],
    #[0, 12, 11, 13, 14, 2, 1, 9, 10, 6, 5, 3, 4, 8, 7],
    #[0, 11, 12, 14, 13, 2, 1, 9, 10, 5, 6, 4, 3, 8, 7],
    #[0, 12, 11, 14, 13, 1, 2, 9, 10, 6, 5, 4, 3, 7, 8],
    #[0, 11, 12, 13, 14, 1, 2, 10, 9, 6, 5, 4, 3, 8, 7],
    #[0, 12, 11, 13, 14, 2, 1, 10, 9, 5, 6, 4, 3, 7, 8],
    #[0, 11, 12, 14, 13, 2, 1, 10, 9, 6, 5, 3, 4, 7, 8],
    #[0, 12, 11, 14, 13, 1, 2, 10, 9, 5, 6, 3, 4, 8, 7],
    #[0, 13, 14, 9, 10, 3, 4, 1, 2, 11, 12, 7, 8, 5, 6],
    #[0, 14, 13, 9, 10, 4, 3, 1, 2, 12, 11, 7, 8, 6, 5],
    #[0, 13, 14, 10, 9, 4, 3, 1, 2, 11, 12, 8, 7, 6, 5],
    #[0, 14, 13, 10, 9, 3, 4, 1, 2, 12, 11, 8, 7, 5, 6],
    #[0, 13, 14, 9, 10, 3, 4, 2, 1, 12, 11, 8, 7, 6, 5],
    #[0, 14, 13, 9, 10, 4, 3, 2, 1, 11, 12, 8, 7, 5, 6],
    #[0, 13, 14, 10, 9, 4, 3, 2, 1, 12, 11, 7, 8, 5, 6],
    #[0, 14, 13, 10, 9, 3, 4, 2, 1, 11, 12, 7, 8, 6, 5],
    #[0, 9, 10, 1, 2, 7, 8, 3, 4, 13, 14, 5, 6, 11, 12],
    #[0, 10, 9, 1, 2, 8, 7, 3, 4, 14, 13, 5, 6, 12, 11],
    #[0, 9, 10, 2, 1, 8, 7, 3, 4, 13, 14, 6, 5, 12, 11],
    #[0, 10, 9, 2, 1, 7, 8, 3, 4, 14, 13, 6, 5, 11, 12],
    #[0, 9, 10, 1, 2, 7, 8, 4, 3, 14, 13, 6, 5, 12, 11],
    #[0, 10, 9, 1, 2, 8, 7, 4, 3, 13, 14, 6, 5, 11, 12],
    #[0, 9, 10, 2, 1, 8, 7, 4, 3, 14, 13, 5, 6, 11, 12],
    #[0, 10, 9, 2, 1, 7, 8, 4, 3, 13, 14, 5, 6, 12, 11]]

private def lookup (rows : Array (Array Nat)) (i : Nat) (x : Point) : Point :=
  ⟨((rows[i]?.getD #[])[x.val]?.getD 0)%15, Nat.mod_lt _ (by decide)⟩

private def center (v : Point) := lookup centers v.val
private def stab (i : Fin 56) := lookup stabilizers i.val

private theorem centers_linear : ∀ v, IsGL (center v) := by decide
private theorem stabs_linear : ∀ i, IsGL (stab i) := by decide

private def L {α} (xs : List α) (f : α → Int) := (xs.map f).sum

private theorem L_add {α} (xs : List α) (f g : α → Int) :
    L xs (fun x => f x + g x) = L xs f + L xs g := by
  induction xs with
  | nil => simp [L]
  | cons x xs ih => simp only [L,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem L_sub {α} (xs : List α) (f g : α → Int) :
    L xs (fun x => f x - g x) = L xs f - L xs g := by
  induction xs with
  | nil => simp [L]
  | cons x xs ih => simp only [L,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem L_mul {α} (xs : List α) (c : Int) (f : α → Int) :
    L xs (fun x => c * f x) = c * L xs f := by
  induction xs with
  | nil => simp [L]
  | cons x xs ih => simpa only [L,List.map_cons,List.sum_cons,Int.mul_add] using congrArg (c*f x + ·) ih

private theorem L_swap {α β} (xs : List α) (ys : List β) (f : α → β → Int) :
    L xs (fun x => L ys (f x)) = L ys (fun y => L xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [L] using ih
  | cons x xs ih =>
    change L ys (f x) + L xs (fun t => L ys (f t)) = L ys (fun y => f x y + L xs (fun t => f t y))
    rw [L_add, ih]

private theorem L_const {α} (xs : List α) (k : Int) :
    L xs (fun _ => k) = (xs.length : Int)*k := by
  induction xs with
  | nil => simp [L]
  | cons x xs ih =>
    change k + L xs (fun _ => k) = ((x::xs).length:Int)*k
    rw [ih]
    simp [Int.add_mul,Int.add_comm]

private theorem L_perm {α} {xs ys : List α} (f : α → Int) (h : xs.Perm ys) :
    L xs f = L ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (f x + ·) ih
  | swap => simp [L,Int.add_left_comm]
  | trans _ _ h g => exact h.trans g

private abbrev points := List.finRange 15
private abbrev ids := List.finRange 56
private def others := (List.finRange 15).erase (0 : Point)
private theorem centers_move : ∀ b, center b b = 0 := by decide
private theorem centers_inv : ∀ b x, center b (center b x) = x := by decide
private theorem stabs_fix : ∀ t, stab t 0 = 0 := by decide
private theorem orbit : ∀ x : Point, x ≠ 0 →
    (ids.map (fun i => stab i x)).Perm (others ++ others ++ others ++ others) := by decide
private theorem base_mean : ∀ a v, L others (fun z => sign a (center v z)) = -1-sign a v := by decide

private def move (b v : Point) (t : Fin 56) (x : Point) :=
  center v (stab t (center b x))

private theorem move_GL (b v : Point) (t : Fin 56) : IsGL (move b v t) :=
  compose (f := center v) (g := fun x => stab t (center b x)) (centers_linear v)
    (compose (f := stab t) (g := center b) (stabs_linear t) (centers_linear b))

private theorem moment (a b v x : Point) :
    L ids (fun i => sign a (move b v i x)) =
      (-4 - 4*sign a v) + (if x = b then 4+60*sign a v else 0) := by
  have hzero : center v 0 = v := by simpa only [centers_move v] using centers_inv v v
  by_cases hx : x = b
  · subst x
    rw [if_pos rfl]
    have hconst : (fun i => sign a (move b v i b)) = (fun _ : Fin 56 => sign a v) := by
      funext i
      rw [move, centers_move,stabs_fix,hzero]
    rw [hconst,L_const]
    change 56 * sign a v = _
    omega
  · have h : center b x ≠ 0 := by
      intro he
      have h₁ := centers_inv b x
      have h₂ := centers_inv b b
      rw [he] at h₁
      rw [centers_move b] at h₂
      exact hx (h₁.symm.trans h₂)
    have hp := L_perm (fun z => sign a (center v z)) (orbit (center b x) h)
    simp only [L, List.map_map, Function.comp_apply, List.map_append, List.sum_append_int] at hp
    have hb := base_mean a v
    unfold L at hb
    simp only [if_neg hx, Int.add_zero]
    change ((ids.map (fun i => sign a (center v (stab i (center b x))))).sum) = _
    change ((ids.map (fun i => sign a (center v (stab i (center b x))))).sum) =
      (((others.map (fun z => sign a (center v z))).sum +
        (others.map (fun z => sign a (center v z))).sum) +
        (others.map (fun z => sign a (center v z))).sum) +
        (others.map (fun z => sign a (center v z))).sum at hp
    rw [hp,hb]
    omega

private theorem L_congr {α} (xs : List α) {f g : α → Int} (h : ∀ x, f x = g x) : L xs f = L xs g :=
  congrArg (L xs) (funext h)

private theorem needle (b : Point) (f : Point → Int) :
    L points (fun y => if y=b then f y else 0) = f b := by
  have h := show ∀ b : Point, L points (fun y => if y=b then 1 else 0) = 1 by decide
  calc
    _ = L points (fun y => f b * (if y=b then 1 else 0)) := by
      apply L_congr
      intro y
      by_cases e : y=b <;> simp [e]
    _ = _ := by rw [L_mul, h, Int.mul_one]

private def common (W : Point → Point → Int) (v : Point) :=
  L points (fun a => L points (fun y => W a y * (-4-4*sign a v)))

private theorem averaged (W : Point → Point → Int) (k : Int)
    (h : ∀ g, IsGL g → weighted W g = k) (b v : Point) :
    common W v + L points (fun a => W a b * (4+60*sign a v)) = 56*k := by
  have he : L ids (fun t => weighted W (move b v t)) = 56*k := by
    have e : (fun t => weighted W (move b v t)) = fun _ : Fin 56 => k :=
      funext (fun t => h _ (move_GL b v t))
    rw [e,L_const]
    rfl
  unfold common
  rw [← he, ← L_add]
  symm
  change L ids (fun t => L points (fun a => L points
      (fun y => W a y * sign a (move b v t y)))) = _
  rw [L_swap]
  apply L_congr
  intro a
  rw [L_swap]
  calc
    _ = L points (fun y => W a y * (-4-4*sign a v) +
          (if y=b then W a y*(4+60*sign a v) else 0)) := by
      apply L_congr
      intro y
      rw [L_mul, moment, Int.mul_add]
      by_cases e : y=b <;> simp [e]
    _ = _ := by rw [L_add, needle]

private theorem gram : ∀ a x : Point, L points (fun v => sign a v*(4+60*sign x v)) =
    (if x=a then 960 else 0) - 64 := by decide

private theorem invert_difference (d : Point → Int)
    (h : ∀ v, L points (fun x => d x*(4+60*sign x v)) = 0)
    (a : Point) : 960*d a - L points (fun x => d x*64) = 0 := by
  have he : L points (fun v => sign a v * L points (fun x => d x*(4+60*sign x v))) = 0 := by
    simp only [h, Int.mul_zero,L_const,Int.mul_zero]
  calc
    960*d a - L points (fun x => d x*64) =
        L points (fun x => (if x=a then 960*d x else 0) - d x*64) := by rw [L_sub,needle]
    _ = L points (fun x => d x * L points (fun v => sign a v*(4+60*sign x v))) := by
      apply L_congr
      intro x
      rw [gram, Int.mul_sub]
      by_cases e : x=a <;> simp [e,Int.mul_comm]
    _ = L points (fun x => L points (fun v => sign a v*(d x*(4+60*sign x v)))) := by
      apply L_congr
      intro x
      rw [← L_mul]
      apply L_congr
      intro v
      simp only [Int.mul_left_comm]
    _ = L points (fun v => sign a v * L points (fun x => d x*(4+60*sign x v))) := by
      rw [L_swap]
      apply L_congr
      intro v
      rw [L_mul]
    _ = 0 := he

/-- Constancy of the signed rank-one-tag histogram on GL(4,2) implies every
two-by-two additive rectangle vanishes. The nested finite sums are over all
fifteen nonzero row and column factors. -/
theorem rectangle (W : Point → Point → Int) (k : Int)
    (h : ∀ g, IsGL g → weighted W g = k) (a a' b b' : Point) :
    W a b + W a' b' = W a b' + W a' b := by
  let d := fun x => W x b - W x b'
  have hd (v : Point) : L points (fun x => d x*(4+60*sign x v)) = 0 := by
    have h₁ := averaged W k h b v
    have h₂ := averaged W k h b' v
    simp only [d,Int.sub_mul,L_sub]
    omega
  have ha := invert_difference d hd a
  have hb := invert_difference d hd a'
  dsimp only [d] at ha hb
  omega

end Matmul4x4.Proofs.OutputTagRigidity
