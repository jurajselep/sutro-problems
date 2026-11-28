
structure Atom (n : Nat) where
  form : Restriction n
  partner : LinVec
  tag : Out → Bool
  pivot : Fin n
  active : form pivot = true

def Atom.column (a : Atom n) (c : Col n) : Vec n :=
  rowScale (a.partner c.1) (exterior a.form a.tag c.2)

def Atom.generators (a : Atom n) : List (Vec n) :=
  atomGenerators a.form a.tag a.pivot

def columns (as : List (Atom n)) (c : Col n) : Vec n :=
  as.foldr (fun a acc => (rowXor n).add (a.column c) acc) (rowXor n).zero

theorem columns_span (as : List (Atom n)) (c : Col n) :
    InSpan (rowXor n) (as.flatMap Atom.generators) (columns as c) := by
  induction as with
  | nil => exact inSpan_zero _ _
  | cons a as ih =>
    change InSpan (rowXor n) (a.generators ++ as.flatMap Atom.generators)
      ((rowXor n).add (a.column c) (columns as c))
    apply inSpan_add
    · apply inSpan_mono _ a.generators (fun v h => inSpan_mem _ _ (by simp [h]))
      exact inSpan_rowScale _ _ (exterior_span _ _ _ _ a.active)
    · exact inSpan_mono _ _ (fun v h => inSpan_mem _ _ (by simp [h])) ih

theorem generators_length (as : List (Atom n)) :
    (as.flatMap Atom.generators).length = (n - 1) * as.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp [Atom.generators, atomGenerators_length, ih, Nat.mul_succ, Nat.add_comm]

structure Product where
  left : LinVec
  right : LinVec
  tag : Out → Bool

def Product.column (p : Product) (u : Fin n → Fin 32) (c : Col n) : Vec n :=
  fun (o,i,j) => p.tag o &&
    ((wedge p.left p.right (u i) c.1 && (j == c.2)) ^^
     (wedge p.left p.right (u j) c.1 && (i == c.2)))

def Product.incidence (p : Product) (u : Fin n → Fin 32) : Nat :=
  let a := p.left ∘ u
  let b := p.right ∘ u
  if a = (fun _ => false) then
    if b = (fun _ => false) then 0 else 1
  else if b = (fun _ => false) ∨ a = b then 1 else 2

private theorem atom_eq (a : Restriction n) (partner : LinVec) (tag : Out → Bool)
    (pivot : Fin n) (h : a pivot = true) (c : Col n) (r : Row n) :
    (Atom.column ⟨a, partner, tag, pivot, h⟩ c) r =
      (partner c.1 && exterior a tag c.2 r) := rfl

/-- One product supplies zero, one or two simple tensors according to the
rank of its two restrictions. -/
theorem Product.decompose (p : Product) (u : Fin n → Fin 32) :
    ∃ as : List (Atom n), as.length = p.incidence u ∧ ∀ c, columns as c = p.column u c := by
  classical
  let a := p.left ∘ u
  let b := p.right ∘ u
  have pivot (f : Restriction n) (h : f ≠ (fun _ => false)) : ∃ i, f i = true := by
    by_contra missing
    apply h
    funext i
    cases e : f i
    · rfl
    · exact (missing ⟨i,e⟩).elim
  by_cases ha : a = (fun _ => false)
  · by_cases hb : b = (fun _ => false)
    · refine ⟨[], by simp [Product.incidence, ← show a = _ from rfl, ← show b = _ from rfl, ha, hb], ?_⟩
      intro c
      funext r
      obtain ⟨o,i,j⟩ := r
      have ai := congrFun ha i
      have aj := congrFun ha j
      have bi := congrFun hb i
      have bj := congrFun hb j
      simp [Product.column, columns, rowXor, wedge, ← show a i = _ from rfl,
        ← show a j = _ from rfl, ← show b i = _ from rfl, ← show b j = _ from rfl,
        ai, aj, bi, bj]
    · obtain ⟨k,hk⟩ := pivot b hb
      refine ⟨[⟨b,p.left,p.tag,k,hk⟩], ?_, ?_⟩
      · simp [Product.incidence, ← show a = _ from rfl, ← show b = _ from rfl, ha, hb]
      · intro c; funext r
        obtain ⟨o,i,j⟩ := r
        have ai : p.left (u i) = false := congrFun ha i
        have aj : p.left (u j) = false := congrFun ha j
        simp only [Product.column, columns, rowXor, atom_eq, exterior, wedge, ai, aj,
          Function.comp_apply, b]
        cases p.tag o <;> cases p.left c.1 <;> cases p.right (u i) <;> cases p.right (u j) <;> rfl
  · obtain ⟨k,hk⟩ := pivot a ha
    by_cases hb : b = (fun _ => false)
    · refine ⟨[⟨a,p.right,p.tag,k,hk⟩], ?_, ?_⟩
      · simp [Product.incidence, ← show a = _ from rfl, ← show b = _ from rfl, ha, hb]
      · intro c; funext r
        obtain ⟨o,i,j⟩ := r
        have bi : p.right (u i) = false := congrFun hb i
        have bj : p.right (u j) = false := congrFun hb j
        simp only [Product.column, columns, rowXor, atom_eq, exterior, wedge, bi, bj,
          Function.comp_apply, a]
        cases p.tag o <;> cases p.right c.1 <;> cases p.left (u i) <;> cases p.left (u j) <;> rfl
    · by_cases he : a = b
      · refine ⟨[⟨a,vAdd p.left p.right,p.tag,k,hk⟩], ?_, ?_⟩
        · simp [Product.incidence, ← show a = _ from rfl, ← show b = _ from rfl, ha, hb, he]
        · intro c; funext r
          obtain ⟨o,i,j⟩ := r
          have ei : p.right (u i) = p.left (u i) := (congrFun he i).symm
          have ej : p.right (u j) = p.left (u j) := (congrFun he j).symm
          simp only [Product.column, columns, rowXor, atom_eq, exterior, wedge, ei, ej,
            vAdd, Function.comp_apply, a]
          cases p.tag o <;> cases p.right c.1 <;> cases p.left c.1 <;>
            cases p.left (u i) <;> cases p.left (u j) <;> rfl
      · obtain ⟨l,hl⟩ := pivot b hb
        refine ⟨[⟨a,p.right,p.tag,k,hk⟩, ⟨b,p.left,p.tag,l,hl⟩], ?_, ?_⟩
        · simp [Product.incidence, ← show a = _ from rfl, ← show b = _ from rfl, ha, hb, he]
        · intro c; funext r
          obtain ⟨o,i,j⟩ := r
          simp only [Product.column, columns, rowXor, atom_eq, exterior, wedge,
            Function.comp_apply, a, b]
          cases p.tag o <;> cases p.right c.1 <;> cases p.left c.1 <;>
            cases p.left (u i) <;> cases p.left (u j) <;>
            cases p.right (u i) <;> cases p.right (u j) <;> rfl
