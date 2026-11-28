import Matmul4x4.Proofs.Pigeonhole
namespace Matmul4x4.Proofs.Cap448Profiles
def capacity (p c d b z h u : Nat) :=
  let spent := 480+2*h+u+2*b+c+8*z
  (2+b)*u - (if spent=4*d+8*p then c*(u-1) else 0)

def necessary (p c d b z h u : Nat) : Bool :=
  let n := 2*p-d-b
  let f := capacity p c d b z h u
  decide (d+b≤2*p ∧ 2*c≤b ∧ 480+2*h+u+2*b+c+8*z≤4*d+8*p ∧
    (d-n-z)*(2-h)≤f ∧ (h=2 → 224≤7*n+4*f) ∧
    (h=3 → 32≤n+f) ∧ (h=4 → u=0 → b=0 → 32≤n ∨ 320≤4*(d-n)+9*n))

abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Multiplications, frequent operands, distinct endpoints, branch excess,
zero-tag leaves, major characters and near characters, respectively. -/
def possibilities : List Profile := [
  (36,0,51,0,0,3,6),
  (36,0,51,0,0,4,1),
  (36,0,51,0,0,4,2),
  (36,0,51,0,0,4,3),
  (36,0,51,0,0,4,4),
  (36,0,51,0,0,5,0),
  (36,0,51,0,0,5,1),
  (36,0,51,0,0,5,2),
  (36,0,51,0,0,6,0),
  (36,0,51,1,0,3,4),
  (36,0,51,1,0,4,0),
  (36,0,51,1,0,4,1),
  (36,0,51,1,0,4,2),
  (36,0,51,1,0,5,0),
  (36,0,51,2,0,4,0),
  (36,1,52,2,0,3,4),
  (36,1,52,2,0,3,5),
  (36,1,52,2,0,4,0),
  (36,1,52,2,0,4,1),
  (36,1,52,2,0,4,2),
  (36,1,52,2,0,4,3),
  (36,1,52,2,0,5,0),
  (36,1,52,2,0,5,1),
  (36,1,52,3,0,4,0),
  (36,1,52,3,0,4,1),
  (37,0,48,0,0,4,0),
  (38,0,46,0,0,2,2),
  (38,0,46,0,0,2,3),
  (38,0,46,0,0,2,4),
  (38,0,46,0,0,3,1),
  (38,0,46,0,0,3,2),
  (38,0,46,0,0,4,0),
  (38,0,46,1,0,2,2),
  (38,1,47,2,0,2,3),
  (39,0,43,0,0,2,0),
  (40,2,44,4,0,0,4),
  (40,2,44,4,0,0,5),
  (40,2,44,4,0,0,6),
  (40,2,44,4,0,1,2),
  (40,2,44,4,0,1,3),
  (40,2,44,4,0,1,4),
  (40,2,44,4,0,2,0),
  (40,2,44,4,0,2,1),
  (40,2,44,4,0,2,2),
  (40,2,44,4,0,3,0)]

open Pigeonhole
def test (p c d : Nat) := (finList 11).all fun b => (finList 3).all fun z =>
  (finList 9).all fun h => (finList 17).all fun u =>
    decide (necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities)
theorem recover (p c d : Nat) (pass : test p c d=true)
    (b : Fin 11) (z : Fin 3) (h : Fin 9) (u : Fin 17) :
    necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ pass b) z) h) u)
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
theorem sweep0 : test 35 0 52=true := by decide +kernel
theorem sweep1 : test 36 0 50=true := by decide +kernel
theorem sweep2 : test 36 0 51=true := by decide +kernel
theorem sweep3 : test 36 1 51=true := by decide +kernel
theorem sweep4 : test 36 1 52=true := by decide +kernel
theorem sweep5 : test 36 2 52=true := by decide +kernel
theorem sweep6 : test 37 0 48=true := by decide +kernel
theorem sweep7 : test 37 1 49=true := by decide +kernel
theorem sweep8 : test 37 2 50=true := by decide +kernel
theorem sweep9 : test 37 3 51=true := by decide +kernel
theorem sweep10 : test 38 0 46=true := by decide +kernel
theorem sweep11 : test 38 1 47=true := by decide +kernel
theorem sweep12 : test 38 2 48=true := by decide +kernel
theorem sweep13 : test 38 3 49=true := by decide +kernel
theorem sweep14 : test 39 0 43=true := by decide +kernel
theorem sweep15 : test 39 1 44=true := by decide +kernel
theorem sweep16 : test 40 2 43=true := by decide +kernel
theorem sweep17 : test 40 2 44=true := by decide +kernel
end Matmul4x4.Proofs.Cap448Profiles
