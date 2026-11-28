/-- Include both the initial and final boundaries of a successful trace. -/
def operandBoundaries (m : Mem) : List Inst → List Mem
  | [] => [m]
  | i :: is => m :: match stepInst m 0 i with
    | none => []
    | some (next, _) => operandBoundaries next is

/-- The boundaries strictly before the end of a successful segment. -/
def operandHistory (past : List Mem) (m : Mem) : List Inst → List Mem
  | [] => past
  | i :: is => match stepInst m 0 i with
    | none => past
    | some (next, _) => operandHistory (m :: past) next is

theorem operandReturns_append (S : Nat) (past : List Mem) (pre tail : List Inst)
    {m cut : Mem} {c cc : Nat} (hr : runOps m c pre = some (cut,cc)) :
    operandReturns S past m (pre ++ tail) =
      operandReturns S past m pre + operandReturns S (operandHistory past m pre) cut tail := by
  induction pre generalizing m cut c cc past with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    subst cut
    simp [operandReturns, operandHistory]
  | cons i is ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      rcases mc with ⟨next, cn⟩
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, operandReturns, operandHistory, hs0]
      rw [ih (m :: past) hr, Nat.add_assoc]

theorem operandHistory_contains (past : List Mem) (pre : List Inst)
    {m cut : Mem} {c cc : Nat} (hr : runOps m c pre = some (cut,cc)) :
    past ⊆ operandHistory past m pre ∧
      ∀ b ∈ operandBoundaries m pre, b = cut ∨ b ∈ operandHistory past m pre := by
  induction pre generalizing m cut c cc past with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    subst cut
    simp [operandHistory, operandBoundaries]
  | cons i is ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      rcases mc with ⟨next, cn⟩
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [operandHistory, operandBoundaries, hs0]
      obtain ⟨hp, hb⟩ := ih (m :: past) hr
      exact ⟨fun _ h => hp (List.mem_cons_of_mem _ h), fun b h =>
        (List.mem_cons.mp h).elim (fun e => Or.inr (hp (e ▸ List.mem_cons_self)))
          (hb b)⟩

private theorem step_writes_one {m next : Mem} {c : Nat} {i : Inst}
    (hs : stepInst m 0 i = some (next,c)) : ∃ d v, next = memSet m d v := by
  cases i with
  | copy d s => obtain ⟨v,_,h⟩ := stepInst_copy_inv hs; exact ⟨d,v,h⟩
  | add d s t => obtain ⟨u,v,_,_,h⟩ := stepInst_add_inv hs; exact ⟨d,polyAdd u v,h⟩
  | sub d s t => obtain ⟨u,v,_,_,h⟩ := stepInst_sub_inv hs; exact ⟨d,polySub u v,h⟩
  | mul d s t => obtain ⟨_,_,v,_,_,_,h⟩ := stepInst_mul_inv hs; exact ⟨d,v,h⟩

private theorem missing_le_returns (S : Nat) (tail : List Inst) :
    ∀ (past : List Mem) (m : Mem) (xs : List LinVec),
      xs.Nodup →
      (∀ x ∈ xs, PastAvailable S past x ∧ ¬ OperandAvailable S m x ∧
        ∃ b ∈ operandBoundaries m tail, OperandAvailable S b x) →
      xs.length ≤ operandReturns S past m tail := by
  induction tail with
  | nil =>
    intro past m xs _ h
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨_,hn,b,hb,he⟩ := h x (by simp)
      simp [operandBoundaries] at hb
      exact False.elim (hn (hb ▸ he))
  | cons i tail ih =>
    intro past m xs hnd h
    cases hs : stepInst m 0 i with
    | none =>
      cases xs with
      | nil => simp
      | cons x xs =>
        obtain ⟨_,hn,b,hb,he⟩ := h x (by simp)
        simp [operandBoundaries, hs] at hb
        exact False.elim (hn (hb ▸ he))
    | some mc =>
      rcases mc with ⟨next,c⟩
      let missing := xs.filter (fun x => decide (¬ OperandAvailable S next x))
      have hm : ∀ x, x ∈ missing ↔ x ∈ xs ∧ ¬ OperandAvailable S next x := by
        intro x
        simp [missing]
      have hrest := ih (m :: past) next missing (hnd.filter _) (by
        intro x hx
        obtain ⟨hx,hnext⟩ := (hm x).mp hx
        obtain ⟨⟨old, ho, hav⟩,habs,b,hb,hba⟩ := h x hx
        refine ⟨⟨old,List.mem_cons_of_mem _ ho,hav⟩,hnext,b,?_,hba⟩
        simp only [operandBoundaries, hs, List.mem_cons] at hb
        exact hb.elim (fun e => False.elim (habs (e ▸ hba))) id)
      rw [operandReturns, hs]
      by_cases he : ∃ x ∈ xs, OperandAvailable S next x
      · obtain ⟨x,hx,ha⟩ := he
        have hret : returnAt S past m next = 1 := by
          obtain ⟨hp,hn,_⟩ := h x hx
          unfold returnAt
          rw [if_pos ⟨x,hp,hn,ha⟩]
        obtain ⟨d,v,rfl⟩ := step_writes_one hs
        have hvx := (arrives_of_write (h x hx).2.1 ha).2.2.2
        have hsub : xs ⊆ x :: missing := by
          intro y hy
          by_cases hva : OperandAvailable S (memSet m d v) y
          · have hvy := (arrives_of_write (h y hy).2.1 hva).2.2.2
            exact List.mem_cons.mpr (Or.inl (hvy.symm.trans hvx))
          · exact List.mem_cons_of_mem _ ((hm y).2 ⟨hy,hva⟩)
        have hlen := hnd.length_le_of_subset hsub
        simp only [List.length_cons] at hlen
        omega
      · have hsub : xs ⊆ missing := fun x hx => (hm x).2 ⟨hx, fun hv => he ⟨x,hx,hv⟩⟩
        have hlen := hnd.length_le_of_subset hsub
        omega

/-- At a cut, all but at most `S` crossing directions must return in the
following segment. An earlier sighting may be at the cut itself. -/
theorem overlap_le_returns (S : Nat) (past : List Mem) (cut : Mem) (tail : List Inst)
    (xs : List LinVec) (hnd : xs.Nodup)
    (hx : ∀ x ∈ xs,
      (∃ b ∈ cut :: past, OperandAvailable S b x) ∧
      (∃ b ∈ operandBoundaries cut tail, OperandAvailable S b x)) :
    xs.length ≤ S + operandReturns S past cut tail := by
  let missing := xs.filter (fun x => decide (¬ OperandAvailable S cut x))
  have hm := missing_le_returns S tail past cut missing (hnd.filter _) (by
    intro x hxm
    have ⟨hmem,habs⟩ : x ∈ xs ∧ ¬ OperandAvailable S cut x := by simpa [missing] using hxm
    obtain ⟨⟨b,hb,hba⟩,hf⟩ := hx x hmem
    refine ⟨⟨b,?_,hba⟩,habs,hf⟩
    exact (List.mem_cons.mp hb).elim (fun e => False.elim (habs (e ▸ hba))) id)
  let cells := (List.range S).map (fun n => lOfPoly ((memGet cut (n+1)).getD []))
  have hsub : xs ⊆ cells ++ missing := by
    intro x hmem
    by_cases ha : OperandAvailable S cut x
    · obtain ⟨a,v,ha,hget,_,_,hval⟩ := ha
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨a-1,List.mem_range.mpr (by omega),by rw [show a-1+1 = a by omega,hget]; exact hval⟩
    · exact List.mem_append_right _ (by simp [missing,hmem,ha])
  have hlen := hnd.length_le_of_subset hsub
  simp [cells] at hlen
  omega

