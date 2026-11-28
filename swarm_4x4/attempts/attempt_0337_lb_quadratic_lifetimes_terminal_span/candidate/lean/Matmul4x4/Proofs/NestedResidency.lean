import Matmul4x4.Locked.Spec

namespace Matmul4x4.Proofs.NestedResidency

/-- One immutable SSA version, live through the last read phase (inclusive). -/
structure Version where
  id : Nat
  birth : Nat
  last : Nat
  weight : Nat

inductive Band where
  | low
  | middle
  | high
  deriving DecidableEq

structure Price where
  time : Nat
  band : Band
  amount : Nat

def charge (p : Price) (v : Version) (b : Band) : Nat :=
  if b = p.band ∧ v.birth ≤ p.time ∧ p.time ≤ v.last then p.amount else 0

def fee (ps : List Price) (v : Version) (b : Band) : Nat :=
  (ps.map fun p => charge p v b).sum

def capacity (p : Price) : Nat :=
  match p.band with
  | .low => 16
  | .middle => 9
  | .high => 0

def spentOnCut (vs : List Version) (assign : Version → Band) (p : Price) : Nat :=
  (vs.map fun v => charge p v (assign v)).sum

def capacityPrice (ps : List Price) : Nat :=
  (ps.map fun p => capacity p * p.amount).sum

def slack (ps : List Price) (slope : Nat) (v : Version) : Nat :=
  max ((1 + slope) * v.weight - fee ps v .low)
      (slope * v.weight - fee ps v .middle)

def read16 (vs : List Version) (assign : Version → Band) : Nat :=
  (vs.map fun v => if assign v = .low then 0 else v.weight).sum

def read25 (vs : List Version) (assign : Version → Band) : Nat :=
  (vs.map fun v => if assign v = .high then v.weight else 0).sum

private theorem sum_le_sum (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_mul (xs : List α) (f : α → Nat) (n : Nat) :
    (xs.map fun x => n * f x).sum = n * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_add]

private theorem fees_eq_cut_sum (vs : List Version) (ps : List Price)
    (assign : Version → Band) :
    (vs.map fun v => fee ps v (assign v)).sum =
      (ps.map fun p => spentOnCut vs assign p).sum := by
  induction ps with
  | nil => simp [fee, show (vs.map fun _ => 0).sum = 0 by induction vs <;> simp [*]]
  | cons p ps ih =>
    simp only [fee, List.map_cons, List.sum_cons] at ih ⊢
    rw [sum_add, ih]
    rfl

/-- Nonnegative cut prices upper-bound the savings from any feasible nested
coloring. Each version can use one band, so only its largest uncovered saving
needs to be charged to the residual budget. -/
theorem weighted_reads (vs : List Version) (ps : List Price) (assign : Version → Band)
    (slope : Nat)
    (hc : ∀ p ∈ ps, spentOnCut vs assign p ≤ capacity p * p.amount) :
    (1 + slope) * (vs.map Version.weight).sum ≤
      read16 vs assign + slope * read25 vs assign +
        capacityPrice ps + (vs.map (slack ps slope)).sum := by
  have hlocal (v : Version) :
      (1 + slope) * v.weight ≤
        ((if assign v = .low then 0 else v.weight) +
        slope * (if assign v = .high then v.weight else 0)) +
        fee ps v (assign v) + slack ps slope v := by
    cases hb : assign v with
    | low =>
      have h := Nat.le_max_left ((1 + slope) * v.weight - fee ps v .low)
        (slope * v.weight - fee ps v .middle)
      simp [slack, Nat.add_mul] at h ⊢
      omega
    | middle =>
      have h := Nat.le_max_right ((1 + slope) * v.weight - fee ps v .low)
        (slope * v.weight - fee ps v .middle)
      simp [slack, Nat.add_mul] at h ⊢
      omega
    | high => simp [Nat.add_mul]; omega
  have h := sum_le_sum vs _ _ (fun v _ => hlocal v)
  simp only [sum_add, sum_mul, fees_eq_cut_sum] at h
  have hcuts := sum_le_sum ps (fun p => spentOnCut vs assign p) _ hc
  unfold capacityPrice read16 read25
  omega

end Matmul4x4.Proofs.NestedResidency
