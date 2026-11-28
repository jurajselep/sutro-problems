import Matmul4x4.Proofs.ResidualDual

namespace SeparatorAudit
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.ResidualDual

def panel : List (Fin 32) := [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def eval (v : LinVec) : Bool := bxor (v 21) (bxor (v 22) (v 30))
def left : EpochForm 16 :=
  fun e r c => ([(4, 22, 1), (4, 30, 1)] : List (Nat × Nat × Nat)).contains (e.val, r.val, c.val)

def right : EpochForm 16 :=
  fun e r c => ([(4, 22, 1), (4, 30, 1), (7, 21, 1), (7, 30, 1)] : List (Nat × Nat × Nat)).contains (e.val, r.val, c.val)

def result : EpochForm 16 :=
  fun e r c => ([(4, 30, 1), (7, 21, 1), (7, 30, 1)] : List (Nat × Nat × Nat)).contains (e.val, r.val, c.val)

theorem eval_add (x y : LinVec) :
    eval (linXorMod.add x y) = bxor (eval x) (eval y) := by
  change bxor (bxor (x 21) (y 21)) (bxor (bxor (x 22) (y 22)) (bxor (x 30) (y 30))) =
    bxor (bxor (x 21) (bxor (x 22) (x 30))) (bxor (y 21) (bxor (y 22) (y 30)))
  cases x 21 <;> cases x 22 <;> cases x 30 <;>
    cases y 21 <;> cases y 22 <;> cases y 30 <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem concrete_separator : ¬ Fits panel left right result := by
  refine excludes_of_separator eval rfl eval_add ?_ (e := 4) (c := 1) ?_ ?_
  · intro w hw
    have check : (columns panel left ++ columns panel right).all (fun w => !eval w) = true := by
      decide
    simpa using List.all_eq_true.mp check w hw
  · decide
  · decide

#print axioms concrete_separator
end SeparatorAudit
