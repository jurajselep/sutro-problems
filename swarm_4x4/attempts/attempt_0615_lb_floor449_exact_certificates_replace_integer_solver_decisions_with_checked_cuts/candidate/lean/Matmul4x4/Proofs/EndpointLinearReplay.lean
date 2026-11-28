namespace Matmul4x4.Proofs.EndpointLinearReplay

structure Box where
  key : Nat
  lo : Int
  hi : Int

structure Row where
  lower : Int
  coeff : Nat → Int

structure Weighted where
  row : Row
  weight : Nat

def total {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldr (fun a b => f a+b) 0

private theorem le_sum {α : Type} (xs : List α) (f g : α → Int)
    (le : ∀ a∈xs,f a≤g a) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    exact Int.add_le_add (le a (.head _)) (ih (fun v h => le v (.tail _ h)))

private theorem add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun a => f a+g a)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a+g a)+total xs _=(f a+total xs f)+(g a+total xs g)
    rw [ih]; omega

private theorem zero {α : Type} (xs : List α) : total xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change 0 + total xs (fun _ => 0)=0; rw [ih]; rfl

private theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun a => total ys (f a))=total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => exact (zero ys).symm
  | cons a xs ih =>
    change total ys (f a)+total xs _=total ys (fun b => f a b+total xs (fun a => f a b))
    rw [add, ih]

private theorem factor {α : Type} (xs : List α) (f : α → Int) (z : Int) :
    total xs (fun a => f a*z)=total xs f*z := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change f a*z+total xs _=(f a+total xs f)*z
    rw [ih,Int.add_mul]

def target (rs : List Weighted) := total rs (fun w => (w.weight:Int)*w.row.lower)
def combined (rs : List Weighted) (j : Nat) := total rs (fun w => (w.weight:Int)*w.row.coeff j)
def ceiling (rs : List Weighted) (b : Box) :=
  let c := combined rs b.key
  if 0≤c then c*b.hi else c*b.lo

/-- Each selected signed inequality is oriented as a lower bound. A
nonnegative integer combination whose required value exceeds the maximum
over the variable intervals rules out every common integer solution. -/
theorem exclude (rs : List Weighted) (bs : List Box)
    (cut : total bs (ceiling rs)<target rs) (x : Nat → Int)
    (box : ∀ b∈bs,b.lo≤x b.key ∧ x b.key≤b.hi)
    (rows : ∀ r∈rs,r.row.lower ≤ total bs (fun b => r.row.coeff b.key*x b.key)) : False := by
  have lo := le_sum rs (fun r => (r.weight:Int)*r.row.lower)
    (fun r => (r.weight:Int)*total bs (fun b => r.row.coeff b.key*x b.key))
    (fun r hr => Int.mul_le_mul_of_nonneg_left (rows r hr) (Int.natCast_nonneg _))
  have distribute (r : Weighted) : (r.weight:Int)*total bs (fun b => r.row.coeff b.key*x b.key) =
      total bs (fun b => ((r.weight:Int)*r.row.coeff b.key)*x b.key) := by
    rw [Int.mul_comm,←factor]
    apply congrArg (total bs)
    funext b
    rw [Int.mul_comm (r.row.coeff b.key*x b.key),Int.mul_assoc]
  simp only [distribute] at lo
  rw [swap] at lo
  simp only [factor] at lo
  change target rs ≤ total bs (fun b => combined rs b.key*x b.key) at lo
  have hi := le_sum bs (fun b => combined rs b.key*x b.key) (ceiling rs) (by
    intro b hb
    dsimp only [ceiling]
    split
    · rename_i pos
      exact Int.mul_le_mul_of_nonneg_left (box b hb).2 pos
    · rename_i neg
      exact Int.mul_le_mul_of_nonpos_left (by omega) (box b hb).1)
  omega

#print axioms exclude
end Matmul4x4.Proofs.EndpointLinearReplay
