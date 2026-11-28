import Matmul4x4.Proofs.ParitySupport
import Matmul4x4.Proofs.ProjectedRank

namespace Matmul4x4.Proofs.WeightedOperandGraph

open Algebra Pigeonhole ParitySupport

/-- Polynomial-basis elements of GF(2)[X]/(X⁴+X+1). -/
abbrev F16 := BitVec 4

def xtime (x : F16) : F16 := (x <<< 1) ^^^ (if x.msb then 3 else 0)

def mul (x y : F16) : F16 :=
  (if y.getLsbD 0 then x else 0) ^^^
  (if y.getLsbD 1 then xtime x else 0) ^^^
  (if y.getLsbD 2 then xtime (xtime x) else 0) ^^^
  (if y.getLsbD 3 then xtime (xtime (xtime x)) else 0)

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

private theorem lookup (test : Fin 16 → Bool)
    (h : (finList 16).all test = true) (x : F16) : test x.toFin = true :=
  forall_fin_of_all _ h x.toFin

private theorem zero_mul_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (mul 0#4 x == 0#4)) = true := by decide
@[simp] theorem zero_mul (x : F16) : mul 0#4 x = 0#4 := by
  exact eq_of_beq (lookup _ zero_mul_checked x)

private theorem mul_zero_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (mul x 0#4 == 0#4)) = true := by decide
@[simp] theorem mul_zero (x : F16) : mul x 0#4 = 0#4 := by
  exact eq_of_beq (lookup _ mul_zero_checked x)

private theorem one_mul_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (mul 1#4 x == x)) = true := by decide
@[simp] theorem one_mul (x : F16) : mul 1#4 x = x := by
  exact eq_of_beq (lookup _ one_mul_checked x)

private theorem mul_one_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (mul x 1#4 == x)) = true := by decide
@[simp] theorem mul_one (x : F16) : mul x 1#4 = x := by
  exact eq_of_beq (lookup _ mul_one_checked x)

private theorem mul_comm_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (finList 16).all (fun iy => let y := BitVec.ofFin iy; (mul x y == mul y x))) = true := by decide
theorem mul_comm (x y : F16) : mul x y = mul y x := by
  exact eq_of_beq (lookup _ (lookup _ mul_comm_checked x) y)

private theorem mul_assoc_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (finList 16).all (fun iy => let y := BitVec.ofFin iy; (finList 16).all (fun iz => let z := BitVec.ofFin iz; (mul (mul x y) z == mul x (mul y z))))) = true := by decide
theorem mul_assoc (x y z : F16) : mul (mul x y) z = mul x (mul y z) := by
  exact eq_of_beq (lookup _ (lookup _ (lookup _ mul_assoc_checked x) y) z)

private theorem mul_add_checked : (finList 16).all (fun ix => let x := BitVec.ofFin ix; (finList 16).all (fun iy => let y := BitVec.ofFin iy; (finList 16).all (fun iz => let z := BitVec.ofFin iz; (mul x (y ^^^ z) == (mul x y ^^^ mul x z))))) = true := by decide
theorem mul_add (x y z : F16) : mul x (y ^^^ z) = (mul x y ^^^ mul x z) := by
  exact eq_of_beq (lookup _ (lookup _ (lookup _ mul_add_checked x) y) z)

theorem add_mul (x y z : F16) : mul (x ^^^ y) z = mul x z ^^^ mul y z := by
  rw [mul_comm _ z, mul_add, mul_comm z x, mul_comm z y]

def sum (xs : List A) (f : A → F16) : F16 :=
  xs.foldr (fun x acc => f x ^^^ acc) 0#4

@[simp] theorem sum_nil (f : A → F16) : sum [] f = 0#4 := rfl
@[simp] theorem sum_cons (x : A) (xs : List A) (f : A → F16) :
    sum (x :: xs) f = f x ^^^ sum xs f := rfl

theorem sum_congr (xs : List A) {f g : A → F16}
    (h : ∀ x ∈ xs, f x = g x) : sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum_cons, sum_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

@[simp] theorem sum_zero (xs : List A) : sum xs (fun _ => 0#4) = 0#4 := by
  induction xs <;> simp [*]

theorem sum_add (xs : List A) (f g : A → F16) :
    sum xs (fun x => f x ^^^ g x) = sum xs f ^^^ sum xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sum_cons, ih]
    ac_rfl

theorem sum_mul (xs : List A) (f : A → F16) (c : F16) :
    sum xs (fun x => mul c (f x)) = mul c (sum xs f) := by
  induction xs <;> simp [mul_add, *]

theorem sum_swap (xs : List A) (ys : List B) (f : A → B → F16) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sum_cons, sum_add, ih]

def gate (b : Bool) (x : F16) : F16 := if b then x else 0#4

@[simp] theorem gate_bit (b : Bool) (x : F16) (k : Nat) :
    (gate b x).getLsbD k = (b && x.getLsbD k) := by cases b <;> simp [gate]

theorem sum_bit (xs : List A) (f : A → F16) (k : Nat) :
    (sum xs f).getLsbD k =
      xs.foldr (fun x acc => bxor ((f x).getLsbD k) acc) false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sum_cons, BitVec.getLsbD_xor, ih, List.foldr_cons]
    generalize (f x).getLsbD k = a
    generalize (xs.foldr (fun x acc => bxor ((f x).getLsbD k) acc) false) = b
    cases a <;> cases b <;> rfl

def weighted (weight : Coeff → F16) (rows : List Tagged) (a b : Fin 32) : F16 :=
  sum rows (fun r => gate (wedge r.u r.v a b) (weight r.tag))

theorem weighted_bit (weight : Coeff → F16) (rows : List Tagged) (a b : Fin 32) (k : Nat) :
    (weighted weight rows a b).getLsbD k =
      expand (fun t => (weight t).getLsbD k) rows a b := by
  unfold weighted
  rw [sum_bit]
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change bxor ((gate (wedge r.u r.v a b) (weight r.tag)).getLsbD k) _ =
      bxor ((weight r.tag).getLsbD k && wedge r.u r.v a b) _
    rw [gate_bit, Bool.and_comm (wedge r.u r.v a b), ih]
    rfl

def tagWeight (coeff : Fin 4 → Fin 4 → F16) (t : Coeff) : F16 :=
  sum (finList 16) (fun i => gate (t ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩)
    (coeff ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩))

theorem tagWeight_bit (coeff : Fin 4 → Fin 4 → F16) (t : Coeff) (k : Nat) :
    (tagWeight coeff t).getLsbD k = selected (fun i j => (coeff i j).getLsbD k) t := by
  unfold tagWeight selected
  rw [sum_bit]
  generalize finList 16 = xs
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons, List.foldr_cons, gate_bit, ih, Bool.and_comm]
    rfl

def target (coeff : Fin 4 → Fin 4 → F16) (a b : Fin 32) : F16 :=
  sum (finList 16) (fun i => gate (cOut ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩ a b)
    (coeff ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩))

theorem target_bit (coeff : Fin 4 → Fin 4 → F16) (a b : Fin 32) (k : Nat) :
    (target coeff a b).getLsbD k = omegaMat4 (fun i j => (coeff i j).getLsbD k) a b := by
  unfold target omegaMat4
  rw [sum_bit]
  generalize finList 16 = xs
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons, gate_bit, ih]
    exact congrArg (fun h => bxor h _) (Bool.and_comm _ _)

theorem weighted_exact (rows : List Tagged)
    (h : ∀ i j : Fin 4, expand (fun t => t i j) rows = cOut i j)
    (coeff : Fin 4 → Fin 4 → F16) :
    weighted (tagWeight coeff) rows = target coeff := by
  funext a b
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k _
  rw [weighted_bit, target_bit]
  have he : (fun t => (tagWeight coeff t).getLsbD k) =
      selected (fun i j => (coeff i j).getLsbD k) := funext (fun t => tagWeight_bit coeff t k)
  rw [he, exact_combination rows _ h]

structure Edge (V : Type) where
  u : V
  v : V
  tag : Coeff

def Edge.tagged (U : V → LinVec) (e : Edge V) : Tagged :=
  ⟨U e.u, U e.v, e.tag⟩

def Edge.entry [DecidableEq V] (weight : Coeff → F16)
    (e : Edge V) (a b : V) : F16 :=
  gate (decide (a = e.u ∧ b = e.v)) (weight e.tag) ^^^
  gate (decide (a = e.v ∧ b = e.u)) (weight e.tag)

/-- Both orientations are added for every slot, so parallel slots add their weights. -/
def adjacency [DecidableEq V] (weight : Coeff → F16) (es : List (Edge V))
    (a b : V) : F16 := sum es (fun e => e.entry weight a b)

theorem adjacency_symm [DecidableEq V] (weight : Coeff → F16) (es : List (Edge V))
    (a b : V) : adjacency weight es a b = adjacency weight es b a := by
  apply sum_congr
  intro e _
  unfold Edge.entry
  rw [BitVec.xor_comm]
  simp only [and_comm]

private theorem sum_eq_delta [DecidableEq V] (vs : List V) (hv : vs.Nodup)
    (v : V) (f : V → F16) :
    sum vs (fun a => if a = v then f a else 0#4) = if v ∈ vs then f v else 0#4 := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = v
    · subst x
      simp [ih hv.tail, (List.nodup_cons.mp hv).1]
    · simp [ih hv.tail, h, Ne.symm h]

abbrev Matrix (A B : Type) := A → B → F16

def transpose (m : Matrix A B) : Matrix B A := fun i j => m j i

def compose (xs : List B) (m : Matrix A B) (n : Matrix B C) : Matrix A C :=
  fun i j => sum xs (fun k => mul (m i k) (n k j))

def operand (U : V → LinVec) : Matrix (Fin 32) V :=
  fun i v => gate (U v i) 1#4

private theorem push_oriented [DecidableEq V] (vs : List V) (hn : vs.Nodup)
    (hm : ∀ v, v ∈ vs) (u v : V) (x y : V → F16) (w : F16) :
    sum vs (fun a => mul (x a) (sum vs (fun b =>
      mul (gate (decide (a = u ∧ b = v)) w) (y b)))) =
      mul (x u) (mul w (y v)) := by
  have hi (a : V) :
      sum vs (fun b => mul (gate (decide (a = u ∧ b = v)) w) (y b)) =
        if a = u then mul w (y v) else 0#4 := by
    by_cases h : a = u
    · simp only [h, true_and, ↓reduceIte]
      have hs : ∀ b, mul (gate (decide (b = v)) w) (y b) =
          if b = v then mul w (y b) else 0#4 := by
        intro b; by_cases hb : b = v <;> simp [gate, hb]
      simpa only [hs, hm v, ite_true] using sum_eq_delta vs hn v (fun b => mul w (y b))
    · simp [h, gate]
  rw [sum_congr vs (fun a _ => congrArg (mul (x a)) (hi a))]
  have hs : ∀ a, mul (x a) (if a = u then mul w (y v) else 0#4) =
      if a = u then mul (x a) (mul w (y v)) else 0#4 := by
    intro a; by_cases ha : a = u <;> simp [ha]
  simpa only [hs, hm u, ite_true] using sum_eq_delta vs hn u (fun a => mul (x a) (mul w (y v)))

/-- Push both graph endpoints through the operand columns. -/
theorem congruence [DecidableEq V] (vs : List V) (hn : vs.Nodup) (hm : ∀ v, v ∈ vs)
    (U : V → LinVec) (weight : Coeff → F16) (es : List (Edge V)) :
    compose vs (operand U) (compose vs (adjacency weight es) (transpose (operand U))) =
      weighted weight (es.map (Edge.tagged U)) := by
  funext i j
  let x := operand U i
  let y := operand U j
  have inner (a : V) : sum vs (fun b => mul (adjacency weight es a b) (y b)) =
      sum es (fun e => sum vs (fun b => mul (e.entry weight a b) (y b))) := by
    calc
      _ = sum vs (fun b => sum es (fun e => mul (e.entry weight a b) (y b))) := by
        apply sum_congr
        intro b _
        simp [adjacency, mul_comm _ (y b), sum_mul]
      _ = _ := sum_swap vs es _
  have outer : compose vs (operand U) (compose vs (adjacency weight es) (transpose (operand U))) i j =
      sum es (fun e => sum vs (fun a => mul (x a)
        (sum vs (fun b => mul (e.entry weight a b) (y b))))) := by
    calc
      _ = sum vs (fun a => mul (x a) (sum es (fun e =>
          sum vs (fun b => mul (e.entry weight a b) (y b))))) := by
        apply sum_congr
        intro a _
        exact congrArg (mul (x a)) (inner a)
      _ = _ := by
        rw [← sum_swap vs es]
        exact sum_congr vs (fun a _ => (sum_mul es _ (x a)).symm)
  rw [outer]
  unfold weighted
  simp only [sum, List.foldr_map]
  change sum es _ = sum es (fun e => gate (wedge (U e.u) (U e.v) i j) (weight e.tag))
  apply sum_congr
  intro e _
  let f (a b : V) := mul (gate (decide (a = e.u ∧ b = e.v)) (weight e.tag)) (y b)
  let g (a b : V) := mul (gate (decide (a = e.v ∧ b = e.u)) (weight e.tag)) (y b)
  have hsplit (a : V) : sum vs (fun b => mul (e.entry weight a b) (y b)) =
      sum vs (f a) ^^^ sum vs (g a) := by
    rw [← sum_add]
    exact sum_congr _ (fun b _ => add_mul _ _ _)
  calc
    _ = sum vs (fun a => mul (x a) (sum vs (f a)) ^^^ mul (x a) (sum vs (g a))) := by
      exact sum_congr _ (fun a _ => (congrArg (mul (x a)) (hsplit a)).trans (mul_add _ _ _))
    _ = sum vs (fun a => mul (x a) (sum vs (f a))) ^^^
        sum vs (fun a => mul (x a) (sum vs (g a))) := sum_add _ _ _
    _ = _ := by
      dsimp only [f, g]
      rw [push_oriented vs hn hm, push_oriented vs hn hm]
      dsimp only [x, y]
      unfold operand wedge
      cases U e.u i <;> cases U e.v i <;> cases U e.u j <;> cases U e.v j <;>
        simp [gate, bxor]

theorem exact_congruence [DecidableEq V] (vs : List V) (hn : vs.Nodup) (hm : ∀ v, v ∈ vs)
    (U : V → LinVec) (es : List (Edge V)) (coef : Fin 4 → Fin 4 → F16)
    (h : ∀ i j, expand (fun t => t i j) (es.map (Edge.tagged U)) = cOut i j) :
    compose vs (operand U)
      (compose vs (adjacency (tagWeight coef) es) (transpose (operand U))) = target coef := by
  rw [congruence vs hn hm, weighted_exact _ h]

def act (xs : List B) (m : Matrix A B) (x : B → F16) : A → F16 :=
  fun i => sum xs (fun j => mul (m i j) (x j))

def vectorXor (I : Type) : XorMod (I → F16) where
  zero := fun _ => 0#4
  add x y := fun i => x i ^^^ y i
  add_zero _ :=  funext (fun _ => BitVec.xor_zero)
  zero_add _ :=  funext (fun _ => BitVec.zero_xor)
  add_comm x y := funext (fun i => BitVec.xor_comm (x i) (y i))
  add_assoc x y z := funext (fun i => BitVec.xor_assoc (x i) (y i) (z i))
  add_self _ :=  funext (fun _ => BitVec.xor_self)

theorem act_add (xs : List B) (m : Matrix A B) (x y : B → F16) :
    act xs m ((vectorXor B).add x y) = (vectorXor A).add (act xs m x) (act xs m y) := by
  funext i
  simp only [act, vectorXor, mul_add, sum_add]

theorem act_compose (ys : List C) (xs : List B)
    (m : Matrix A B) (n : Matrix B C) :
    act ys (compose xs m n) = act xs m ∘ act ys n := by
  funext v i
  simp only [act, compose, Function.comp_apply]
  simp only [mul_comm (sum xs _) _, ← sum_mul xs, ← sum_mul ys, sum_swap ys xs]
  apply sum_congr
  intro j _
  apply sum_congr
  intro k _
  rw [← mul_assoc (m i j) (n j k) (v k), mul_comm (v k) (mul (m i j) (n j k))]

end Matmul4x4.Proofs.WeightedOperandGraph
