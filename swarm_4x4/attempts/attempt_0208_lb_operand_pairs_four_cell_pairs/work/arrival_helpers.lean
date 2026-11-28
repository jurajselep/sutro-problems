/-- A nonzero direction with zero quadratic projection resident at tier `S`. -/
def OperandAvailable (S : Nat) (m : Mem) (x : LinVec) : Prop :=
  ∃ a v, (0 < a ∧ a ≤ S) ∧ memGet m a = some v ∧ isQZero v ∧
    lOfPoly v ≠ vZero ∧ lOfPoly v = x

private def PastAvailable (S : Nat) (past : List Mem) (x : LinVec) : Prop :=
  ∃ m ∈ past, OperandAvailable S m x

/-- Charge one episode when a previously available operand direction enters
the cheap tier after an absence. A single write can return at most one direction. -/
noncomputable def returnAt (S : Nat) (past : List Mem) (m next : Mem) : Nat :=
  if ∃ x, PastAvailable S past x ∧ ¬ OperandAvailable S m x ∧ OperandAvailable S next x
  then 1 else 0

noncomputable def operandReturns (S : Nat) (past : List Mem) (m : Mem) : List Inst → Nat
  | [] => 0
  | i :: is => match stepInst m 0 i with
    | none => 0
    | some (next, _) => returnAt S past m next + operandReturns S (m :: past) next is

private def CoversPast (S : Nat) (past : List Mem) (cheap : List LinVec) : Prop :=
  ∀ x, PastAvailable S past x → x ∈ cheap

private theorem advancePast {S past cheap next} {m : Mem}
    (hp : CoversPast S past cheap) (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m)
    (hsub : cheap ⊆ next) : CoversPast S (m :: past) next := by
  intro x hx
  obtain ⟨n, hn, ha⟩ := hx
  rcases List.mem_cons.mp hn with rfl | hn
  · obtain ⟨a,v,ha,hm,hz,hl,rfl⟩ := ha
    exact hsub (hk a v ha hm hz hl)
  · exact hsub (hp _ ⟨n,hn,ha⟩)

private theorem arrives_of_write {S m d v x} (h₁ : ¬ OperandAvailable S m x)
    (h₂ : OperandAvailable S (memSet m d v) x) :
    (0 < d ∧ d ≤ S) ∧ isQZero v ∧ lOfPoly v ≠ vZero ∧ lOfPoly v = x := by
  obtain ⟨a,w,ha,hm,hz,hl,he⟩ := h₂
  by_cases hd : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact ⟨ha,hz,hl,he⟩
  · rw [memGet_memSet_ne _ _ hd] at hm
    exact False.elim (h₁ ⟨a,w,ha,hm,hz,hl,he⟩)

private theorem noReturn {S past m d v}
    (h : (0 < d ∧ d ≤ S) → isQZero v → lOfPoly v ≠ vZero →
      OperandAvailable S m (lOfPoly v)) :
    returnAt S past m (memSet m d v) = 0 := by
  unfold returnAt
  split
  · rename_i he
    obtain ⟨x,_,h₁,h₂⟩ := he
    obtain ⟨ha,hq,hl,rfl⟩ := arrives_of_write h₁ h₂
    exact False.elim (h₁ (h ha hq hl))
  · rfl

private noncomputable def recordFresh (S d : Nat) (v : Poly) (cheap : List LinVec) :=
  if 0 < d ∧ d ≤ S ∧ lOfPoly v ∉ cheap then lOfPoly v :: cheap else cheap

private theorem recordFresh_subset (S d : Nat) (v : Poly) (cheap : List LinVec) :
    cheap ⊆ recordFresh S d v cheap := by
  intro x hx
  unfold recordFresh
  split
  · exact List.Mem.tail _ hx
  · exact hx

private theorem writeFresh {S d : Nat} {m : Mem} {v : Poly} {cheap : List LinVec}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m) :
    Known (fun a => 0 < a ∧ a ≤ S) (recordFresh S d v cheap) (memSet m d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    by_cases h : lOfPoly v ∈ cheap <;> simp [recordFresh, ha.1, ha.2, h]
  · rw [memGet_memSet_ne _ _ he] at hm
    exact recordFresh_subset S d v cheap (hk a w ha hm hz hl)

private theorem recordFresh_payment {S past m d v cheap} (hp : CoversPast S past cheap) :
    (recordFresh S d v cheap).length + returnAt S past m (memSet m d v) ≤ cheap.length + 1 := by
  unfold returnAt
  split
  · rename_i hr
    obtain ⟨x,hseen,h₁,h₂⟩ := hr
    obtain ⟨_,_,_,rfl⟩ := arrives_of_write h₁ h₂
    simp [recordFresh, hp _ hseen]
  · unfold recordFresh
    split <;> simp

