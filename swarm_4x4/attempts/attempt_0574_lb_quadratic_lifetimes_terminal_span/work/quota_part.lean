
def totalColumns (ps : List Product) (u : Fin n → Fin 32) (c : Col n) : Vec n :=
  ps.foldr (fun p acc => (rowXor n).add (p.column u c) acc) (rowXor n).zero

noncomputable def totalIncidence (ps : List Product) (u : Fin n → Fin 32) : Nat :=
  (ps.map (fun p => p.incidence u)).sum

private theorem columns_append (as bs : List (Atom n)) (c : Col n) :
    columns (as ++ bs) c = (rowXor n).add (columns as c) (columns bs c) := by
  induction as with
  | nil => exact ((rowXor n).zero_add _).symm
  | cons a as ih =>
    change (rowXor n).add (a.column c) (columns (as ++ bs) c) = _
    rw [ih]
    exact ((rowXor n).add_assoc ..).symm

theorem decompose (ps : List Product) (u : Fin n → Fin 32) :
    ∃ as : List (Atom n), as.length = totalIncidence ps u ∧
      ∀ c, columns as c = totalColumns ps u c := by
  induction ps with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨as, ha, ea⟩ := p.decompose u
    obtain ⟨bs, hb, eb⟩ := ih
    refine ⟨as ++ bs, ?_, ?_⟩
    · simp [totalIncidence, ha, hb, Nat.add_comm]
    · intro c
      rw [columns_append, ea, eb]
      rfl

def combine (target : Col n → Vec n) (cs : List (Col n)) : Vec n :=
  cs.foldr (fun c acc => (rowXor n).add (target c) acc) (rowXor n).zero

/-- An identity minor formed from column combinations certifies the incidence quota. -/
theorem incidence_quota (ps : List Product) (u : Fin n → Fin 32)
    (target : Col n → Vec n) (witnesses : List (List (Col n))) (obs : Nat → Row n)
    (correct : ∀ c, target c = totalColumns ps u c)
    (pivots : ∀ i j, i < witnesses.length → j < witnesses.length →
      nthDef (rowXor n).zero (witnesses.map (combine target)) i (obs j) = (i == j)) :
    witnesses.length ≤ (n - 1) * totalIncidence ps u := by
  obtain ⟨as, ha, ea⟩ := decompose ps u
  let gs := as.flatMap Atom.generators
  let vs := witnesses.map (combine target)
  have sl : ∀ cs, InSpan (rowXor n) gs (combine target cs) := by
    intro cs
    induction cs with
    | nil => exact inSpan_zero _ _
    | cons c cs ih =>
      apply inSpan_add
      · rw [correct, ← ea]
        exact columns_span _ _
      · exact ih
  have h := pivots_le_length (rowXor n) gs vs (fun j v => v (obs j))
    (fun _ => rfl) (fun _ _ _ => rfl)
    (by simpa [vs] using pivots)
    (by
      intro v hv
      obtain ⟨cs, _, rfl⟩ := List.mem_map.mp hv
      exact sl cs)
  simpa [gs, vs, generators_length, ha] using h
