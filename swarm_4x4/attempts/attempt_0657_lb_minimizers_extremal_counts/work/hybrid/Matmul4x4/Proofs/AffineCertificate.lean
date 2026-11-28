import Lean

namespace Matmul4x4.Proofs.AffineCertificate

/-- An affine inequality represents an integer constant plus a dot product, required
to be nonnegative. Missing coefficients and missing variable values are zero. -/
abbrev Row := Int × List Int

def dot : List Int → List Int → Int
  | [], _ => 0
  | a :: as, xs => a * xs.headD 0 + dot as xs.tail

def eval (xs : List Int) (r : Row) : Int := r.1 + dot r.2 xs

def addCoeffs : List Int → List Int → List Int
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

def add (a b : Row) : Row := (a.1 + b.1, addCoeffs a.2 b.2)
def scale (w : Nat) (a : Row) : Row := ((w : Int) * a.1, a.2.map ((w : Int) * ·))
def zero : Row := (0, [])

private theorem dot_add (a b xs : List Int) :
    dot (addCoeffs a b) xs = dot a xs + dot b xs := by
  induction a generalizing b xs with
  | nil => simp [addCoeffs, dot]
  | cons a as ih =>
    cases b with
    | nil => simp [addCoeffs, dot]
    | cons b bs => simp only [addCoeffs, dot, ih, Int.add_mul]; omega

private theorem dot_scale (w : Int) (a xs : List Int) :
    dot (a.map (w * ·)) xs = w * dot a xs := by
  induction a generalizing xs with
  | nil => simp [dot]
  | cons a as ih => simp [dot, ih, Int.mul_add, Int.mul_assoc]

private theorem eval_add (a b : Row) (xs : List Int) :
    eval xs (add a b) = eval xs a + eval xs b := by
  simp only [eval, add, dot_add]
  omega

private theorem eval_scale (w : Nat) (a : Row) (xs : List Int) :
    eval xs (scale w a) = (w : Int) * eval xs a := by
  simp [eval, scale, dot_scale, Int.mul_add]

def unit : Nat → Int → List Int
  | 0, a => [a]
  | i + 1, a => 0 :: unit i a

def value (xs : List Int) : Nat → Int
  | 0 => xs.headD 0
  | i + 1 => value xs.tail i

private theorem dot_unit (i : Nat) (a : Int) (xs : List Int) :
    dot (unit i a) xs = a * value xs i := by
  induction i generalizing xs with
  | zero => simp [unit, dot, value]
  | succ i ih => simp [unit, dot, value, ih]

def weighted (rows : List Row) : List (Nat × Nat) → Row
  | [] => zero
  | (i, w) :: rest => add (scale w (rows[i]?.getD zero)) (weighted rows rest)

def Valid (xs : List Int) (rows : List Row) : Prop :=
  ∀ r ∈ rows, 0 ≤ eval xs r

private theorem weighted_sound (xs : List Int) (rows : List Row) (h : Valid xs rows)
    (weights : List (Nat × Nat)) : 0 ≤ eval xs (weighted rows weights) := by
  induction weights with
  | nil => simp [weighted, eval, dot, zero]
  | cons pair rest ih =>
    obtain ⟨i,w⟩ := pair
    have hi : 0 ≤ eval xs (rows[i]?.getD zero) := by
      cases he : rows[i]? with
      | none => simp [eval, zero, dot]
      | some r => exact h r (List.mem_of_getElem? he)
    rw [weighted, eval_add, eval_scale]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hi) ih

private theorem dot_all_zero (a xs : List Int) (h : a.all (· == 0) = true) : dot a xs = 0 := by
  induction a generalizing xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [dot, h.1, ih _ h.2]

inductive Tree where
  | close (weights : List (Nat × Nat))
  | witness (equalities : List (Nat × Int))
  | split (index : Nat) (bound : Int) (lo hi : Tree)

def lower (i : Nat) (b : Int) : Row := (b, unit i (-1))
def upper (i : Nat) (b : Int) : Row := (-b - 1, unit i 1)

def Tree.check (rows : List Row) (allowed : List (List (Nat × Int))) : Tree → Bool
  | .close weights =>
    let r := weighted rows weights
    (r.1 < 0) && r.2.all (· == 0)
  | .witness eqs =>
    allowed.contains eqs && eqs.all (fun (i, b) =>
      rows.contains (lower i b) && rows.contains (upper i (b - 1)))
  | .split i b lo hi =>
    lo.check (lower i b :: rows) allowed && hi.check (upper i b :: rows) allowed

theorem Valid.cons {xs : List Int} {rows : List Row} {r : Row} (hr : 0 ≤ eval xs r)
    (hs : Valid xs rows) : Valid xs (r :: rows) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hr
  · exact hs x hx

theorem valid_nil (xs : List Int) : Valid xs [] := by simp [Valid]

theorem Tree.soundWith (xs : List Int) (rows : List Row) (t : Tree)
    {allowed : List (List (Nat × Int))}
    (hc : t.check rows allowed = true) (hs : Valid xs rows)
    (excluded : ∀ eqs ∈ allowed, (∀ (e : Nat × Int), e ∈ eqs → value xs e.1 = e.2) → False) :
    False := by
  induction t generalizing rows with
  | close weights =>
    have hn := weighted_sound xs rows hs weights
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [eval, dot_all_zero _ _ hc.2, Int.add_zero] at hn
    exact Int.not_lt_of_ge hn hc.1
  | witness eqs =>
    simp only [Tree.check, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hc
    apply excluded eqs hc.1
    rintro ⟨i,b⟩ hm
    have h := hc.2 (i,b) hm
    change value xs i = b
    have hl := hs _ h.1
    have hu := hs _ h.2
    simp only [eval, lower, upper, dot_unit] at hl hu
    omega
  | split i b lo hi ihlo ihhi =>
    simp only [Tree.check, Bool.and_eq_true] at hc
    by_cases h : value xs i ≤ b
    · apply ihlo _ hc.1 (Valid.cons ?_ hs)
      simp only [eval, lower, dot_unit]
      omega
    · apply ihhi _ hc.2 (Valid.cons ?_ hs)
      simp only [eval, upper, dot_unit]
      omega

theorem Tree.sound (xs : List Int) (rows : List Row) (t : Tree)
    (hc : t.check rows [] = true) (hs : Valid xs rows) : False :=
  t.soundWith xs rows hc hs (by simp)

end Matmul4x4.Proofs.AffineCertificate
