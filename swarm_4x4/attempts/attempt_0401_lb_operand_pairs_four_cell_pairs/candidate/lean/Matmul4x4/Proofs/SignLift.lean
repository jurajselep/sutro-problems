import Matmul4x4.Locked.Spec

namespace Matmul4x4.SignLift

/-- Scalar expressions obtained by unrolling arithmetic, including sign inputs. -/
inductive Expr where
  | const (value : Int)
  | var (index : Nat)
  | add (left right : Expr)
  | mul (left right : Expr)

def Expr.eval (values : Nat → Int) : Expr → Int
  | .const n => n
  | .var i => values i
  | .add a b => a.eval values + b.eval values
  | .mul a b => a.eval values * b.eval values

def Expr.derivative (values changes : Nat → Int) : Expr → Int
  | .const _ => 0
  | .var i => changes i
  | .add a b => a.derivative values changes + b.derivative values changes
  | .mul a b => a.derivative values changes * b.eval values +
      a.eval values * b.derivative values changes

theorem Expr.derivative_add (e : Expr) (values d f : Nat → Int) :
    e.derivative values (fun i => d i + f i) =
      e.derivative values d + e.derivative values f := by
  induction e with
  | const n => simp [Expr.derivative]
  | var i => rfl
  | add a b ha hb =>
    simp only [Expr.derivative, ha, hb]
    omega
  | mul a b ha hb =>
    simp only [Expr.derivative, ha, hb, Int.add_mul, Int.mul_add]
    omega

/-- All interactions between changes of size two disappear modulo four. -/
theorem Expr.even_step (e : Expr) (values changes : Nat → Int) :
    ∃ remainder : Int,
      e.eval (fun i => values i + 2 * changes i) =
        e.eval values + 2 * e.derivative values changes + 4 * remainder := by
  induction e with
  | const n => exact ⟨0, by simp [Expr.eval, Expr.derivative]⟩
  | var i => exact ⟨0, by simp [Expr.eval, Expr.derivative]⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨r + s, by simp only [Expr.eval, Expr.derivative, hr, hs]; omega⟩
  | mul a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    let x := a.eval values
    let y := b.eval values
    let dx := a.derivative values changes
    let dy := b.derivative values changes
    refine ⟨r*y + x*s + (dx + 2*r)*(dy + 2*s), ?_⟩
    simp only [Expr.eval, Expr.derivative, hr, hs]
    change (x + 2*dx + 4*r)*(y + 2*dy + 4*s) =
      x*y + 2*(dx*y + x*dy) + 4*(r*y + x*s + (dx + 2*r)*(dy + 2*s))
    grind

def sumChanges (changes : List (Nat → Int)) (i : Nat) : Int :=
  (changes.map (fun change => change i)).sum

/-- The total carry is the sum of the individual observable carries modulo four. -/
theorem Expr.independent_changes (e : Expr) (values : Nat → Int)
    (changes : List (Nat → Int)) :
    ∃ remainder : Int,
      e.eval (fun i => values i + 2 * sumChanges changes i) - e.eval values =
        (changes.map (fun change =>
          e.eval (fun i => values i + 2 * change i) - e.eval values)).sum +
          4 * remainder := by
  induction changes with
  | nil =>
    exact ⟨0, by simp [sumChanges]⟩
  | cons change rest ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := e.even_step values change
    obtain ⟨t, ht⟩ := e.even_step values (sumChanges rest)
    obtain ⟨u, hu⟩ := e.even_step values (fun i => change i + sumChanges rest i)
    simp only [Expr.derivative_add] at hu
    refine ⟨u - s - t + r, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    change e.eval (fun i => values i + 2 * (change i + sumChanges rest i)) - e.eval values =
      (e.eval (fun i => values i + 2 * change i) - e.eval values) +
        (rest.map (fun change =>
          e.eval (fun i => values i + 2 * change i) - e.eval values)).sum +
        4 * (u - s - t + r)
    omega

end Matmul4x4.SignLift
