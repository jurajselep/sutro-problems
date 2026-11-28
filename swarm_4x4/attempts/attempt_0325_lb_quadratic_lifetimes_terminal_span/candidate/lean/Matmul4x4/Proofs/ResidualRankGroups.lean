import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.ResidualRankGroups

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole

/-- Separate contributions of cut versions and later multiplications,
    including when their sum cancels. -/
structure TaggedForm where
  carry : QuadForm
  fresh : QuadForm

def TaggedForm.add (u v : TaggedForm) : TaggedForm :=
  ⟨qAdd u.carry v.carry, qAdd u.fresh v.fresh⟩

def TaggedForm.total (u : TaggedForm) : QuadForm :=
  qAdd u.carry u.fresh

theorem total_add (u v : TaggedForm) :
    (u.add v).total = qAdd u.total v.total := by
  funext i j
  change bxor (bxor (u.carry i j) (v.carry i j)) (bxor (u.fresh i j) (v.fresh i j)) =
    bxor (bxor (u.carry i j) (u.fresh i j)) (bxor (v.carry i j) (v.fresh i j))
  cases u.carry i j <;> cases v.carry i j <;> cases u.fresh i j <;>
    cases v.fresh i j <;> rfl

open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

/-- Cut values start entirely in the carry tag. -/
def tagCut (mem : Mem) (a : Nat) : TaggedForm :=
  ⟨qOfPoly ((memGet mem a).getD []), qZero⟩

def tagWrite (tags : Nat → TaggedForm) (next : Mem) (inst : Inst) : TaggedForm :=
  match inst with
  | .copy _ src => tags src
  | .add _ a b | .sub _ a b => (tags a).add (tags b)
  | .mul dst _ _ => ⟨qZero, qOfPoly ((memGet next dst).getD [])⟩

def tagStep (tags : Nat → TaggedForm) (next : Mem) (inst : Inst) (addr : Nat) :
    TaggedForm :=
  if addr = instDst inst then tagWrite tags next inst else tags addr

def Reconstructs (tags : Nat → TaggedForm) (mem : Mem) : Prop :=
  ∀ addr v, memGet mem addr = some v → (tags addr).total = qOfPoly v

theorem tagCut_reconstructs (mem : Mem) : Reconstructs (tagCut mem) mem := by
  intro addr v h
  simp [tagCut, h, TaggedForm.total]
  funext a b
  exact bxor_false _

theorem tagStep_reconstructs {tags : Nat → TaggedForm} {mem next : Mem}
    {inst : Inst} {cost cost' : Nat} (before : Reconstructs tags mem)
    (step : stepInst mem cost inst = some (next, cost')) :
    Reconstructs (tagStep tags next inst) next := by
  intro addr v read
  by_cases dest : addr = instDst inst
  · simp only [tagStep, dest, ite_true]
    subst addr
    cases inst with
    | copy dst src =>
      obtain ⟨val, atSrc, rfl⟩ := stepInst_copy_inv step
      change (tags src).total = qOfPoly v
      simp [instDst, memGet_memSet_eq] at read
      exact read ▸ before src val atSrc
    | add dst a b =>
      obtain ⟨x, y, atA, atB, rfl⟩ := stepInst_add_inv step
      change ((tags a).add (tags b)).total = qOfPoly v
      simp [instDst, memGet_memSet_eq] at read
      rw [← read, total_add, before a x atA, before b y atB, qOfPoly_polyAdd]
    | sub dst a b =>
      obtain ⟨x, y, atA, atB, rfl⟩ := stepInst_sub_inv step
      change ((tags a).add (tags b)).total = qOfPoly v
      simp [instDst, memGet_memSet_eq] at read
      rw [← read, total_add, before a x atA, before b y atB, qOfPoly_polySub]
    | mul dst a b =>
      change memGet next dst = some v at read
      simp [tagWrite, read, TaggedForm.total]
      funext i j
      exact false_bxor _
  · simp only [tagStep, dest, ite_false]
    exact before addr v (stepInst_other_eq step dest ▸ read)

/-- Replay the tags along the same writes as the concrete execution. -/
def tagReplay (mem : Mem) (tags : Nat → TaggedForm) : List Inst → Nat → TaggedForm
  | [], addr => tags addr
  | inst :: rest, addr =>
    match stepInst mem 0 inst with
    | none => tags addr
    | some (next, _) => tagReplay next (tagStep tags next inst) rest addr

theorem tagReplay_reconstructs {mem final : Mem} {cost cost' : Nat}
    {ops : List Inst} {tags : Nat → TaggedForm} (before : Reconstructs tags mem)
    (run : runOps mem cost ops = some (final, cost')) :
    Reconstructs (tagReplay mem tags ops) final := by
  induction ops generalizing tags mem cost with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    exact run.1 ▸ before
  | cons inst rest ih =>
    simp only [runOps] at run
    cases step : stepInst mem cost inst with
    | none => simp [step] at run
    | some state =>
      obtain ⟨next, nextCost⟩ := state
      simp only [step] at run
      obtain ⟨_, stepZero⟩ := stepInst_zero_of_some step
      simpa only [tagReplay, stepZero] using ih (tagStep_reconstructs before step) run

/-- Each residual rank group can retain its own pivot coordinates. -/
def sketch (pivots : List (Fin 32 × Fin 32)) (q : QuadForm) : List Bool :=
  pivots.map fun p => q p.1 p.2

theorem sketch_qAdd (pivots : List (Fin 32 × Fin 32)) (u v : QuadForm) :
    sketch pivots (qAdd u v) =
      List.zipWith bxor (sketch pivots u) (sketch pivots v) := by
  induction pivots with
  | nil => rfl
  | cons p ps ih =>
    change bxor (u p.1 p.2) (v p.1 p.2) :: sketch ps (qAdd u v) =
      bxor (u p.1 p.2) (v p.1 p.2) :: List.zipWith bxor (sketch ps u) (sketch ps v)
    rw [ih]

theorem sketch_add (pivots : List (Fin 32 × Fin 32)) (u v : TaggedForm) :
    sketch pivots (u.add v).carry =
      List.zipWith bxor (sketch pivots u.carry) (sketch pivots v.carry) ∧
    sketch pivots (u.add v).fresh =
      List.zipWith bxor (sketch pivots u.fresh) (sketch pivots v.fresh) :=
  ⟨sketch_qAdd pivots _ _, sketch_qAdd pivots _ _⟩

def ExactRank (q : QuadForm) (rank : Nat) : Prop :=
  ImDimLe q rank ∧ ∀ n, ImDimLe q n → rank ≤ n

private theorem cancel_left (u v : QuadForm) : qAdd (qAdd u v) v = u := by
  funext i j
  cases hu : u i j <;> cases hv : v i j <;> simp [qAdd, hu, hv, bxor]

private theorem cancel_right (u v : QuadForm) : qAdd (qAdd u v) u = v := by
  funext i j
  cases hu : u i j <;> cases hv : v i j <;> simp [qAdd, hu, hv, bxor]

theorem rank_triangle {u v : QuadForm} {a b c : Nat}
    (hu : ExactRank u a) (hv : ExactRank v b) (hw : ExactRank (qAdd u v) c) :
    c ≤ a + b ∧ a ≤ c + b ∧ b ≤ c + a :=
  ⟨hw.2 _ (imDimLe_add hu.1 hv.1),
   hu.2 _ (cancel_left u v ▸ imDimLe_add hw.1 hv.1),
   hv.2 _ (cancel_right u v ▸ imDimLe_add hw.1 hu.1)⟩

/-- A nonzero binary output that has not appeared among the cheap operands
    requires an expensive surviving operand or two distinct cheap addresses. -/
theorem novel_binary_ports {S a b : Nat} {u v : QuadForm} {seen : List QuadForm}
    (sameAddress : a = b → u = v)
    (seenLeft : a ≤ S → u ∈ seen) (seenRight : b ≤ S → v ∈ seen)
    (nonzero : qAdd u v ≠ qZero) (novel : qAdd u v ∉ seen) :
    (S < a ∧ u ≠ qZero) ∨ (S < b ∧ v ≠ qZero) ∨
      (a ≤ S ∧ b ≤ S ∧ a ≠ b ∧ u ≠ qZero ∧ v ≠ qZero) := by
  classical
  by_cases left : S < a ∧ u ≠ qZero
  · exact Or.inl left
  by_cases right : S < b ∧ v ≠ qZero
  · exact Or.inr (Or.inl right)
  have neLeft : u ≠ qZero := by
    intro eq
    have cancel : qAdd u v = v := by
      rw [eq]
      funext i j
      exact false_bxor _
    have nv : v ≠ qZero := fun hv => nonzero (cancel.trans hv)
    have hb : b ≤ S := by
      by_cases h : b ≤ S
      · exact h
      · exact False.elim (right ⟨by omega, nv⟩)
    apply novel
    rw [cancel]
    exact seenRight hb
  have neRight : v ≠ qZero := by
    intro eq
    have cancel : qAdd u v = u := by
      rw [eq]
      funext i j
      exact bxor_false _
    have ha : a ≤ S := by
      by_cases h : a ≤ S
      · exact h
      · exact False.elim (left ⟨by omega, neLeft⟩)
    apply novel
    rw [cancel]
    exact seenLeft ha
  have ha : a ≤ S := by
    by_cases h : a ≤ S
    · exact h
    · exact False.elim (left ⟨by omega, neLeft⟩)
  have hb : b ≤ S := by
    by_cases h : b ≤ S
    · exact h
    · exact False.elim (right ⟨by omega, neRight⟩)
  have distinct : a ≠ b := by
    intro h
    have eq := sameAddress h
    subst v
    apply nonzero
    funext i j
    exact bxor_self _
  exact Or.inr (Or.inr ⟨ha, hb, distinct, neLeft, neRight⟩)

/-- Fresh products have rank at most two before passing to a quotient.
    Test representatives so the coordinate reduction need not preserve rank. -/
def SmallInQuotient (project : QuadForm → QuadForm) (q : QuadForm) : Prop :=
  ∃ representative, project representative = q ∧ ImDimLe representative 2

theorem wedge_small_in_quotient (project : QuadForm → QuadForm) (u v : LinVec) :
    SmallInQuotient project (project (wedge u v)) :=
  ⟨wedge u v, rfl, imDimLe_wedge u v⟩

/-- Charge a first appearance of a non-fresh form to one expensive
    operand or two cheap operands. The predicate can use rank in the quotient
    by settled outputs, so any form with a rank-two representative is fresh. -/
inductive AppearanceTrace (small : QuadForm → Prop) : List QuadForm → List QuadForm → Nat → Nat → Prop
  | done (seen : List QuadForm) : AppearanceTrace small seen seen 0 0
  | carry {seen final : List QuadForm} {low high : Nat} {q : QuadForm}
      (old : q ∈ seen) (rest : AppearanceTrace small (q :: seen) final low high) :
      AppearanceTrace small seen final low high
  | fresh {seen final : List QuadForm} {low high : Nat} {q : QuadForm}
      (freshEnough : small q) (rest : AppearanceTrace small (q :: seen) final low high) :
      AppearanceTrace small seen final low high
  | cheap {seen final : List QuadForm} {low high : Nat} {q : QuadForm}
      (rest : AppearanceTrace small (q :: seen) final low high) :
      AppearanceTrace small seen final (low + 2) high
  | expensive {seen final : List QuadForm} {low high : Nat} {q : QuadForm}
      (rest : AppearanceTrace small (q :: seen) final low high) :
      AppearanceTrace small seen final low (high + 1)

private theorem paid_appearances {small : QuadForm → Prop} {seed final : List QuadForm} {low high : Nat}
    (trace : AppearanceTrace small seed final low high) :
    ∃ paid : List QuadForm, 2 * paid.length ≤ low + 2 * high ∧
      ∀ q ∈ final, ¬small q → q ∈ seed ++ paid := by
  induction trace with
  | done seed =>
    exact ⟨[], by simp, fun _ h _ => List.mem_append_left _ h⟩
  | carry old _ ih =>
    obtain ⟨paid, hlen, hmem⟩ := ih
    refine ⟨paid, hlen, ?_⟩
    intro q hq hlarge
    rcases List.mem_cons.mp (by simpa only [List.cons_append] using hmem q hq hlarge) with he | hm
    · exact List.mem_append_left _ (he.symm ▸ old)
    · exact hm
  | fresh freshEnough _ ih =>
    obtain ⟨paid, hlen, hmem⟩ := ih
    refine ⟨paid, hlen, ?_⟩
    intro q hq hlarge
    rcases List.mem_cons.mp (by simpa only [List.cons_append] using hmem q hq hlarge) with he | hm
    · exact False.elim (hlarge (he.symm ▸ freshEnough))
    · exact hm
  | @cheap seen _ low high x _ ih =>
    obtain ⟨paid, hlen, hmem⟩ := ih
    refine ⟨x :: paid, by simp only [List.length_cons]; omega, ?_⟩
    intro q hq hlarge
    simp only [List.mem_append, List.mem_cons] at *
    rcases hmem q hq hlarge with (same | old) | paidMem
    · exact Or.inr (Or.inl same)
    · exact Or.inl old
    · exact Or.inr (Or.inr paidMem)
  | @expensive seen _ low high x _ ih =>
    obtain ⟨paid, hlen, hmem⟩ := ih
    refine ⟨x :: paid, by simp only [List.length_cons]; omega, ?_⟩
    intro q hq hlarge
    simp only [List.mem_append, List.mem_cons] at *
    rcases hmem q hq hlarge with (same | old) | paidMem
    · exact Or.inr (Or.inl same)
    · exact Or.inl old
    · exact Or.inr (Or.inr paidMem)

/-- The joint count avoids charging the same write twice across rank groups.
    With one free cheap address the cheap action is unavailable. -/
theorem target_appearance_floor {small : QuadForm → Prop} {seed final targets : List QuadForm} {low high : Nat}
    (trace : AppearanceTrace small seed final low high)
    (unique : targets.Nodup) (finished : targets ⊆ final)
    (missing : ∀ q ∈ targets, q ∉ seed)
    (large : ∀ q ∈ targets, ¬small q) :
    2 * targets.length ≤ low + 2 * high := by
  obtain ⟨paid, hlen, hmem⟩ := paid_appearances trace
  have included : targets ⊆ paid := by
    intro q hq
    exact (List.mem_append.mp (hmem q (finished hq) (large q hq))).resolve_left (missing q hq)
  have h := unique.length_le_of_subset included
  omega

/-- The seed length can instead bound all initially available target forms.
    Only one seed is possible at a cut with one free cheap cell. -/
theorem one_cell_appearance_floor {small : QuadForm → Prop} {seed final targets : List QuadForm} {high : Nat}
    (trace : AppearanceTrace small seed final 0 high) (one : seed.length ≤ 1)
    (unique : targets.Nodup) (finished : targets ⊆ final)
    (large : ∀ q ∈ targets, ¬small q) :
    targets.length ≤ 1 + high := by
  obtain ⟨paid, hlen, hmem⟩ := paid_appearances trace
  have included : targets ⊆ seed ++ paid := by
    intro q hq
    exact hmem q (finished hq) (large q hq)
  have bound := unique.length_le_of_subset included
  rw [List.length_append] at bound
  omega

end Matmul4x4.Proofs.ResidualRankGroups
