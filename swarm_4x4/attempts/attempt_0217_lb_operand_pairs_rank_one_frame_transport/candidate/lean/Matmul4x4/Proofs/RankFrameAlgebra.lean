import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.RankFrameAlgebra
open Pigeonhole
abbrev I := Fin 4
abbrev V4 := I → Bool
abbrev Mat := I → V4
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def s4 (f : I → Bool) := bxor (bxor (f 0) (f 1)) (bxor (f 2) (f 3))
def dot (x y : V4) := s4 (fun i => x i && y i)
def tr (a : Mat) : Mat := fun i j => a j i
def applyV (x : V4) (a : Mat) : V4 := fun j => dot x (fun i => a i j)
def mul (a b : Mat) : Mat := fun i => applyV (a i) b
def idM : Mat := fun i j => i.val == j.val
def base (i : I) : V4 := idM i
def frob (a b : Mat) := s4 (fun i => dot (a i) (b i))
def outer (a b : V4) : Mat := fun i j => a i && b j

private theorem and_sum (b : Bool) (f : I→Bool) : (b && s4 f) = s4 (fun i => b && f i) := by
  cases b <;> simp only [Bool.false_and,Bool.true_and,Bool.and_true,Bool.and_false] <;> rfl
private theorem sum_and (b : Bool) (f : I→Bool) : (s4 f && b) = s4 (fun i => f i && b) := by
  cases b <;> simp only [Bool.false_and,Bool.true_and,Bool.and_true,Bool.and_false] <;> rfl
private theorem swap (f : I→I→Bool) : s4 (fun i => s4 (f i)) = s4 (fun j => s4 (fun i => f i j)) := by
  simp only [s4,bxor_assoc,bxor_comm,bxor_left_comm]

theorem dot_comm (x y : V4) : dot x y = dot y x := by simp only [dot,Bool.and_comm]
theorem tr_tr (a : Mat) : tr (tr a)=a := rfl

private theorem delta (f : V4) (i : I) : dot f (base i) = f i := by
  have vals : ∀ x : I, x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by decide
  rcases vals i with h|h|h|h <;> subst i
  · change bxor (bxor (f 0 && true) (f 1 && false)) (bxor (f 2 && false) (f 3 && false)) = _
    simp [bxor_false,false_bxor]
  · change bxor (bxor (f 0 && false) (f 1 && true)) (bxor (f 2 && false) (f 3 && false)) = _
    simp [bxor_false,false_bxor]
  · change bxor (bxor (f 0 && false) (f 1 && false)) (bxor (f 2 && true) (f 3 && false)) = _
    simp [bxor_false,false_bxor]
  · change bxor (bxor (f 0 && false) (f 1 && false)) (bxor (f 2 && false) (f 3 && true)) = _
    simp [bxor_false,false_bxor]

theorem dot_base (f : V4) (i : I) : dot f (base i) = f i := delta f i

private theorem sym_id : ∀ i j : I, idM i j=idM j i := by decide

theorem apply_id (x : V4) : applyV x idM=x := by
  funext i; change dot x (fun j => idM j i) = x i
  rw [show (fun j => idM j i)=base i from funext (fun j => sym_id j i),delta]

theorem base_apply (a : Mat) (i : I) : applyV (base i) a=a i := by
  funext j; rw [applyV,dot_comm,delta]

theorem mul_id (a : Mat) : mul a idM=a := funext (fun i => apply_id (a i))
theorem id_mul (a : Mat) : mul idM a=a := funext (fun i => base_apply a i)

theorem apply_mul (x : V4) (a b : Mat) : applyV (applyV x a) b = applyV x (mul a b) := by
  funext j
  simp only [applyV,mul,dot,sum_and,and_sum]
  rw [swap]
  simp only [Bool.and_assoc]

theorem mul_assoc (x a b : Mat) : mul (mul x a) b=mul x (mul a b) := funext (fun i => apply_mul (x i) a b)

theorem tr_mul (a b : Mat) : tr (mul a b)=mul (tr b) (tr a) := by
  funext i j; simp only [tr,mul,applyV,dot,Bool.and_comm]

theorem tr_id : tr idM=idM := by funext i j; exact sym_id j i

theorem dot_apply (x y : V4) (a : Mat) : dot (applyV x a) y = dot x (applyV y (tr a)) := by
  simp only [dot,applyV,tr,sum_and,and_sum]
  rw [swap]
  simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem frob_tr (a b : Mat) : frob (tr a) (tr b)=frob a b := by
  unfold frob dot tr; exact swap _

theorem frob_right (w b p : Mat) : frob w (mul b p)=frob (mul w (tr p)) b := by
  unfold frob; congr 1; funext i
  change dot (w i) (applyV (b i) p)=dot (applyV (w i) (tr p)) (b i)
  rw [dot_apply,tr_tr]

theorem frob_left (w q b : Mat) : frob w (mul (tr q) b)=frob (mul q w) b := by
  rw [←frob_tr w, tr_mul, tr_tr, frob_right,←tr_mul q w, frob_tr]

/-- A rank-one coefficient tag evaluates on a matrix through the indicated
row and column, using the same Frobenius pairing as every other tag. -/
theorem frob_outer (a b : V4) (m : Mat) : frob (outer a b) m = dot (applyV a m) b := by
  simp only [frob,outer,dot,applyV,sum_and]
  rw [swap]
  simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

structure Inverse (p pi : Mat) : Prop where
  left : mul p pi=idM
  right : mul pi p=idM

theorem Inverse.sym {p pi : Mat} (h : Inverse p pi) : Inverse pi p := ⟨h.right,h.left⟩
theorem Inverse.transposed {p pi : Mat} (h : Inverse p pi) : Inverse (tr p) (tr pi) := by
  constructor
  · rw [←tr_mul,h.right,tr_id]
  · rw [←tr_mul,h.left,tr_id]

theorem cancel {p pi : Mat} (h : Inverse p pi) (x : V4) : applyV (applyV x p) pi=x := by rw [apply_mul,h.left,apply_id]

def change (p q b : Mat) := mul (tr q) (mul b p)

theorem change_frob (w p q b : Mat) : frob w (change p q b) = frob (mul (mul q w) (tr p)) b := by
  rw [change,frob_left,frob_right]

theorem change_apply (p q b : Mat) (x : V4) : applyV x (change p q b)=applyV (applyV (applyV x (tr q)) b) p := by
  rw [change,←apply_mul,←apply_mul]

theorem change_cancel {p pi q qi : Mat} (hp : Inverse p pi) (hq : Inverse q qi) (b : Mat) : change pi qi (change p q b)=b := by
  unfold change
  rw [mul_assoc (tr q) (mul b p) pi,mul_assoc b p pi,hp.left,mul_id,←mul_assoc (tr qi) (tr q) b,←tr_mul q qi,hq.left,tr_id,id_mul]

end Matmul4x4.Proofs.RankFrameAlgebra
