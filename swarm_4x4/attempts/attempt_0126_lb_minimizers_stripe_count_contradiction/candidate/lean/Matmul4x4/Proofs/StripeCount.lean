import Std

namespace Matmul4x4.Proofs.StripeCount

abbrev Point := Fin 15
def points := List.finRange 15

def gridCount (q : Point → Point → Bool) : Nat :=
  (points.map (fun x => points.countP (q x))).sum

theorem gridCount_flat (q : Point → Point → Bool) :
    gridCount q = (points.flatMap (fun x => points.map (fun y => (x,y)))).countP
      (fun t => q t.1 t.2) := by
  simp [gridCount, List.countP_flatMap, Function.comp_def, List.countP_map]

def dot (u v : Point) : Bool :=
  let t := (u.val+1) &&& (v.val+1)
  xor (xor (t.testBit 0) (t.testBit 1)) (xor (t.testBit 2) (t.testBit 3))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private theorem orth_three : ∀ a b c : Point, ∃ u : Point,
    dot u a = false ∧ dot u b = false ∧ dot u c = false := by decide

theorem orth_small (xs : List Point) (h : xs.length < 4) :
    ∃ u : Point, ∀ x ∈ xs, dot u x = false := by
  cases xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs =>
    cases xs with
    | nil =>
      obtain ⟨u,ha,_,_⟩ := orth_three a a a
      exact ⟨u, by simpa using ha⟩
    | cons b xs =>
      cases xs with
      | nil =>
        obtain ⟨u,ha,hb,_⟩ := orth_three a b b
        exact ⟨u, by simpa using And.intro ha hb⟩
      | cons c xs =>
        cases xs with
        | nil =>
          obtain ⟨u,ha,hb,hc⟩ := orth_three a b c
          exact ⟨u, by simpa using And.intro ha (And.intro hb hc)⟩
        | cons d xs => simp at h; omega

private theorem sum_if {α : Type} (xs : List α) (p : α → Bool) (k l : Nat) :
    (xs.map (fun x => if p x then k else l)).sum =
      xs.countP p * k + xs.countP (fun x => !p x) * l := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [ih, hx, Nat.add_mul] <;> omega

private theorem counts_complement {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p + xs.countP (fun x => !p x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e] <;> omega

private theorem count_const (p : Bool) : points.countP (fun _ => p) = if p then 15 else 0 := by
  cases p <;> decide

private theorem coverage (r c : Point → Bool) :
    gridCount (fun x y => r x || c y) = points.countP r * 15 +
      points.countP (fun x => !r x) * points.countP c := by
  unfold gridCount
  have row (x : Point) : points.countP (fun y => r x || c y) =
      if r x then 15 else points.countP c := by
    cases e : r x <;> simp [e, count_const]
  rw [List.map_congr_left (fun x _ => row x)]
  exact sum_if points r 15 (points.countP c)

private theorem row_ones (r : Point → Bool) :
    gridCount (fun x _ => r x) = points.countP r * 15 := by
  unfold gridCount
  rw [List.map_congr_left (fun x _ => count_const (r x))]
  simpa using sum_if points r 15 0

private theorem col_ones (c : Point → Bool) :
    gridCount (fun _ y => c y) = 15 * points.countP c := by
  unfold gridCount
  change (points.map (Function.const Point (points.countP c))).sum = _
  rw [List.map_const, List.sum_replicate_nat]
  rfl

/-- The nonzero factor pairs meet every product of two complements of binary hyperplanes. -/
def SeesOutputs (W : Point → Point → Nat) : Prop :=
  ∀ u v : Point, ∃ x y : Point, W x y > 0 ∧ dot u x = true ∧ dot v y = true

private theorem four_lines (r c : Point → Bool) (W : Point → Point → Nat)
    (h : SeesOutputs W) (hc : ∀ x y, W x y > 0 → r x || c y) :
    4 ≤ points.countP r ∨ 4 ≤ points.countP c := by
  apply Classical.byContradiction
  intro hn
  have hr : (points.filter r).length < 4 := by rw [← List.countP_eq_length_filter]; omega
  have hh : (points.filter c).length < 4 := by rw [← List.countP_eq_length_filter]; omega
  obtain ⟨u,hu⟩ := orth_small _ hr
  obtain ⟨v,hv⟩ := orth_small _ hh
  obtain ⟨x,y,hw,hx,hy⟩ := h u v
  rcases Bool.or_eq_true_iff.mp (hc x y hw) with a | b
  · have := hu x (List.mem_filter.mpr ⟨List.mem_finRange x,a⟩); simp_all
  · have := hv y (List.mem_filter.mpr ⟨List.mem_finRange y,b⟩); simp_all

/-- A nonnegative rectangular-additive weight array seeing all output tests, with at most
60 occupied tags, consists of four parallel stripes. In particular its number of entries
of weight one is a multiple of 15. -/
theorem sixty_stripes (W : Point → Point → Nat)
    (rect : ∀ i k j l, W i j + W k l = W i l + W k j)
    (hspan : SeesOutputs W)
    (hsize : gridCount (fun x y => decide (0 < W x y)) ≤ 60) :
    gridCount (fun x y => decide (0 < W x y)) = 60 ∧
      15 ∣ gridCount (fun x y => decide (W x y = 1)) := by
  obtain ⟨i,j,zero⟩ : ∃ i j, W i j = 0 := by
    apply Classical.byContradiction
    intro hn
    have full : (fun x y => decide (0 < W x y)) = (fun _ _ => true) := by
      funext x y
      have nz : W x y ≠ 0 := fun e => hn ⟨x,y,e⟩
      simp [Nat.pos_of_ne_zero nz]
    rw [full, row_ones, count_const] at hsize
    contradiction
  let r := fun x => decide (0 < W x j)
  let c := fun y => decide (0 < W i y)
  have add (x y : Point) : W x y = W x j + W i y := by have := rect x i y j; omega
  have hrule : (fun x y => decide (0 < W x y)) = (fun x y => r x || c y) := by
    funext x y
    simp [r,c,add x y,Nat.add_pos_iff_pos_or_pos]
  have hline := four_lines r c W hspan (by
    intro x y hp
    have := congrFun (congrFun hrule x) y
    simpa [hp] using this.symm)
  let nr := points.countP r
  let nc := points.countP c
  let missing := points.countP (fun x => !r x)
  have com : nr + missing = 15 := by
    simpa [nr,missing,points] using counts_complement points r
  rw [hrule, coverage] at hsize ⊢
  change nr * 15 + missing * nc ≤ 60 at hsize
  change nr * 15 + missing * nc = 60 ∧ _ at *
  rcases hline with hrow | hcol
  · change 4 ≤ nr at hrow
    have nr4 : nr = 4 := by omega
    have m11 : missing = 11 := by omega
    rw [nr4,m11] at hsize ⊢
    have nc0 : nc = 0 := by omega
    have all0 (y : Point) : W i y = 0 := by
      have hf := List.countP_eq_zero.mp nc0 y (List.mem_finRange y)
      simp [c] at hf; exact hf
    have same : (fun x y => decide (W x y = 1)) = (fun x _ => decide (W x j = 1)) := by
      funext x y; rw [add x y, all0, Nat.add_zero]
    rw [same, row_ones, nc0]
    exact ⟨rfl, ⟨_,Nat.mul_comm _ _⟩⟩
  · change 4 ≤ nc at hcol
    have hl := Nat.mul_le_mul_left missing hcol
    have nr0 : nr = 0 := by omega
    have m15 : missing = 15 := by omega
    rw [nr0,m15] at hsize ⊢
    have nc4 : nc = 4 := by omega
    have all0 (x : Point) : W x j = 0 := by
      have hf := List.countP_eq_zero.mp nr0 x (List.mem_finRange x)
      simp [r] at hf; exact hf
    have same : (fun x y => decide (W x y = 1)) = (fun _ y => decide (W i y = 1)) := by
      funext x y; rw [add x y, all0, Nat.zero_add]
    rw [same, col_ones, nc4]
    exact ⟨rfl, ⟨_,rfl⟩⟩

theorem exclude (W : Point → Point → Nat) (rect : ∀ i k j l, W i j + W k l = W i l + W k j)
    (span : SeesOutputs W) (p d : Nat)
    (pair : (p=35 ∧ d=50) ∨ (p=36 ∧ d=48))
    (support : gridCount (fun x y => decide (0 < W x y)) ≤ p + (2*p-d))
    (saturated : gridCount (fun x y => decide (0 < W x y)) = p + (2*p-d) →
      gridCount (fun x y => decide (W x y = 1)) = 2*p-d) : False := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    obtain ⟨hs, ⟨k,hk⟩⟩ := sixty_stripes W rect span (by omega) <;>
    first | omega | (have := saturated (by omega); omega)

end Matmul4x4.Proofs.StripeCount
