
/-- The coefficient of a tagged product sum at a pair of input indices. -/
def contraction (ps : List Product) (o : Out) (u v : Fin 32) : Bool :=
  ps.foldr (fun p acc => (p.tag o && wedge p.left p.right u v) ^^ acc) false

theorem totalColumns_eq (ps : List Product) (u : Fin n → Fin 32)
    (v : Fin 32) (x : Fin n) (o : Out) (i j : Fin n) :
    totalColumns ps u (v,x) (o,i,j) =
      ((contraction ps o (u i) v && (j == x)) ^^
       (contraction ps o (u j) v && (i == x))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.column u (v,x) (o,i,j) ^^ totalColumns ps u (v,x) (o,i,j)) = _
    rw [ih]
    simp only [contraction, List.foldr_cons, Product.column]
    cases p.tag o <;> cases wedge p.left p.right (u i) v <;>
      cases wedge p.left p.right (u j) v <;>
      cases ps.foldr (fun p acc => (p.tag o && wedge p.left p.right (u i) v) ^^ acc) false <;>
      cases ps.foldr (fun p acc => (p.tag o && wedge p.left p.right (u j) v) ^^ acc) false <;>
      cases (i == x) <;> cases (j == x) <;> rfl
