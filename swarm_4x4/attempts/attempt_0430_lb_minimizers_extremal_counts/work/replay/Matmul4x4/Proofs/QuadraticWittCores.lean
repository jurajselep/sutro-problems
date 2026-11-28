import Matmul4x4.Proofs.LeafCharacterInverses

namespace Matmul4x4.Proofs.QuadraticWittCores

/-- Removing a leaf splits off one hyperbolic plane. -/
theorem leaf_identity (x y rest : Bool) :
    ((x && y) ^^ (y && rest)) = ((x ^^ rest) && y) := by
  cases x <;> cases y <;> cases rest <;> decide

/-- Shortening a path by two splits off one hyperbolic plane.
The endpoints may be equal, in which case the residual term is linear on bits. -/
theorem path_identity (a u v b : Bool) :
    (((a && u) ^^ (u && v)) ^^ (v && b)) =
      (((u ^^ b) && (v ^^ a)) ^^ (a && b)) := by
  cases a <;> cases u <;> cases v <;> cases b <;> decide

private def path (odd a b midpoint : Bool) : Bool :=
  if odd then a && b else (a && midpoint) ^^ (midpoint && b)

private def theta (p q r : Bool) (x : Fin 32) : Bool :=
  (path p (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 2) ^^
    path q (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 3)) ^^
    path r (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 4)

private def figureEight (p q : Bool) (x : Fin 32) : Bool :=
  path p (x.val.testBit 0) (x.val.testBit 0) (x.val.testBit 2) ^^
    path q (x.val.testBit 0) (x.val.testBit 0) (x.val.testBit 3)

private def dumbbell (p q r : Bool) (x : Fin 32) : Bool :=
  (path p (x.val.testBit 0) (x.val.testBit 0) (x.val.testBit 2) ^^
    path q (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 3)) ^^
    path r (x.val.testBit 1) (x.val.testBit 1) (x.val.testBit 4)

private def gauss (q : Fin 32 → Bool) : Int :=
  ((List.finRange 32).map fun x => if q x then -1 else 1).sum

/-- The unused midpoint coordinates multiply the sum by a positive power of two. -/
theorem theta_nonnegative : ∀ p q r : Bool, 0 ≤ gauss (theta p q r) := by decide

theorem figure_eight_nonnegative : ∀ p q : Bool, 0 ≤ gauss (figureEight p q) := by decide

theorem dumbbell_negative_iff :
    ∀ p q r : Bool, gauss (dumbbell p q r) < 0 ↔ p = true ∧ q = true ∧ r = true := by
  decide

theorem odd_dumbbell_sum : gauss (dumbbell true true true) = -16 := by decide

end Matmul4x4.Proofs.QuadraticWittCores
