import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.EpochResidualRanks

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

/-- One component of the quadratic replay. The flag selects the multiplication
    writes belonging to this component. -/
def epochWrite (select : Bool) (tag : Nat → QuadForm) (next : Mem) : Inst → QuadForm
  | .copy _ a => tag a
  | .add _ a b | .sub _ a b => qAdd (tag a) (tag b)
  | .mul dst _ _ => if select then qOfPoly ((memGet next dst).getD []) else qZero

def epochStep (select : Bool) (tag : Nat → QuadForm) (next : Mem) (inst : Inst) :
    Nat → QuadForm :=
  fun a => if a = instDst inst then epochWrite select tag next inst else tag a

private theorem xor_reorder (u v w x : QuadForm) :
    qAdd (qAdd u v) (qAdd w x) = qAdd (qAdd u w) (qAdd v x) := by
  funext i j
  change bxor (bxor (u i j) (v i j)) (bxor (w i j) (x i j)) =
    bxor (bxor (u i j) (w i j)) (bxor (v i j) (x i j))
  cases u i j <;> cases v i j <;> cases w i j <;> cases x i j <;> rfl

private theorem add_zero_right (q : QuadForm) : qAdd q qZero = q := by
  funext i j
  exact bxor_false _

private theorem add_zero_left (q : QuadForm) : qAdd qZero q = q := by
  funext i j
  exact false_bxor _

/-- Recombining an epoch with its complement recovers the physical value. -/
theorem epochStep_recombines {mem next : Mem} {cost cost' : Nat} {inst : Inst}
    {inEpoch outEpoch : Nat → QuadForm} (select : Bool)
    (before : ∀ a v, memGet mem a = some v →
      qAdd (inEpoch a) (outEpoch a) = qOfPoly v)
    (step : stepInst mem cost inst = some (next, cost')) :
    ∀ a v, memGet next a = some v →
      qAdd (epochStep select inEpoch next inst a)
        (epochStep (!select) outEpoch next inst a) = qOfPoly v := by
  intro a v read
  by_cases dest : a = instDst inst
  · subst a
    simp only [epochStep, ite_true]
    cases inst with
    | copy dst src =>
      obtain ⟨val, atSrc, rfl⟩ := stepInst_copy_inv step
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at read
      subst v
      exact before src val atSrc
    | add dst a b =>
      obtain ⟨x, y, atA, atB, rfl⟩ := stepInst_add_inv step
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at read
      subst v
      simp only [epochWrite, qOfPoly_polyAdd]
      rw [xor_reorder, before a x atA, before b y atB]
    | sub dst a b =>
      obtain ⟨x, y, atA, atB, rfl⟩ := stepInst_sub_inv step
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at read
      subst v
      simp only [epochWrite, qOfPoly_polySub]
      rw [xor_reorder, before a x atA, before b y atB]
    | mul dst a b =>
      change memGet next dst = some v at read
      cases select <;> simp [epochWrite, read, add_zero_left, add_zero_right]
  · simp only [epochStep, dest, ite_false]
    exact before a v (stepInst_other_eq step dest ▸ read)

/-- The selector uses the instruction index, so the same replay accepts any
    interval between permanent output writes. -/
def epochReplay (select : Nat → Bool) (index : Nat) (mem : Mem)
    (tag : Nat → QuadForm) : List Inst → Nat → QuadForm
  | [] => tag
  | inst :: rest =>
    match stepInst mem 0 inst with
    | none => tag
    | some (next, _) =>
      epochReplay select (index + 1) next (epochStep (select index) tag next inst) rest

theorem epochReplay_recombines {mem final : Mem} {cost cost' : Nat} {ops : List Inst}
    {inEpoch outEpoch : Nat → QuadForm} (select : Nat → Bool) (index : Nat)
    (before : ∀ a v, memGet mem a = some v →
      qAdd (inEpoch a) (outEpoch a) = qOfPoly v)
    (run : runOps mem cost ops = some (final, cost')) :
    ∀ a v, memGet final a = some v →
      qAdd (epochReplay select index mem inEpoch ops a)
        (epochReplay (fun i => !select i) index mem outEpoch ops a) = qOfPoly v := by
  induction ops generalizing mem cost index inEpoch outEpoch with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    simpa only [epochReplay, ← run.1] using before
  | cons inst rest ih =>
    simp only [runOps] at run
    cases step : stepInst mem cost inst with
    | none => simp [step] at run
    | some state =>
      obtain ⟨next, nextCost⟩ := state
      simp only [step] at run
      obtain ⟨_, stepZero⟩ := stepInst_zero_of_some step
      simpa only [epochReplay, stepZero] using
        ih (index + 1) (epochStep_recombines (select index) before step) run

/-- A surviving cut version carries no contribution from later products.
    This applies to high reads that are forced to use original cut versions. -/
theorem epochReplay_unwritten (select : Nat → Bool) (index addr : Nat)
    (mem : Mem) (tag : Nat → QuadForm) (ops : List Inst)
    (survives : ∀ inst ∈ ops, addr ≠ instDst inst) :
    epochReplay select index mem tag ops addr = tag addr := by
  induction ops generalizing index mem tag with
  | nil => rfl
  | cons inst rest ih =>
    cases step : stepInst mem 0 inst with
    | none => simp only [epochReplay, step]
    | some state =>
      obtain ⟨next, _⟩ := state
      simp only [epochReplay, step]
      rw [ih _ _ _ (fun op hin => survives op (List.mem_cons_of_mem _ hin))]
      simp [epochStep, survives inst (List.mem_cons_self ..)]

theorem fresh_zero_on_cut_version (select : Nat → Bool) (index addr : Nat)
    (mem : Mem) (ops : List Inst) (survives : ∀ inst ∈ ops, addr ≠ instDst inst) :
    epochReplay select index mem (fun _ => qZero) ops addr = qZero :=
  epochReplay_unwritten select index addr mem _ ops survives

/-- Keep the entries of one output block. The mask may include both symmetric
    entries of each matrix-product monomial. -/
def restrict (mask : Fin 32 → Fin 32 → Bool) (q : QuadForm) : QuadForm :=
  fun i j => if mask i j then q i j else false

theorem restrict_qAdd (mask : Fin 32 → Fin 32 → Bool) (u v : QuadForm) :
    restrict mask (qAdd u v) = qAdd (restrict mask u) (restrict mask v) := by
  funext i j
  cases h : mask i j <;> simp [restrict, qAdd, h]
  rfl

def ExactRank (q : QuadForm) (n : Nat) : Prop :=
  ImDimLe q n ∧ ∀ m, ImDimLe q m → n ≤ m

private theorem cancel_left (u v : QuadForm) : qAdd (qAdd u v) v = u := by
  funext i j
  cases hu : u i j <;> cases hv : v i j <;> simp [qAdd, hu, hv, bxor]

private theorem cancel_right (u v : QuadForm) : qAdd (qAdd u v) u = v := by
  funext i j
  cases hu : u i j <;> cases hv : v i j <;> simp [qAdd, hu, hv, bxor]

theorem block_rank_triangle {mask : Fin 32 → Fin 32 → Bool} {u v : QuadForm}
    {a b c : Nat} (left : ExactRank (restrict mask u) a)
    (right : ExactRank (restrict mask v) b)
    (result : ExactRank (restrict mask (qAdd u v)) c) :
    c ≤ a + b ∧ a ≤ c + b ∧ b ≤ c + a := by
  rw [restrict_qAdd] at result
  refine ⟨result.2 _ (imDimLe_add left.1 right.1), left.2 _ ?_, right.2 _ ?_⟩
  · simpa only [cancel_left] using imDimLe_add result.1 right.1
  · simpa only [cancel_right] using imDimLe_add result.1 left.1

/-- A rank excess over the eligible operand bounds forces a read outside that
    class. Including zero physical values in the eligible class ensures that
    the excluded operand is a charged quadratic read even with cancellation. -/
theorem binary_charged_of_rank_excess {mem : Mem} {tag : Nat → QuadForm}
    {a b : Nat} {x y : Poly} {eligible : Nat → Prop} {cap : Nat → Nat}
    (atA : memGet mem a = some x) (atB : memGet mem b = some y)
    (bound : ∀ addr value, memGet mem addr = some value →
      (eligible addr ∨ isQZero value) → ImDimLe (tag addr) (cap addr))
    (excess : ¬ ImDimLe (qAdd (tag a) (tag b)) (cap a + cap b)) :
    (¬ eligible a ∧ isQNonZero x) ∨ (¬ eligible b ∧ isQNonZero y) := by
  classical
  by_cases left : ¬ eligible a ∧ isQNonZero x
  · exact Or.inl left
  by_cases right : ¬ eligible b ∧ isQNonZero y
  · exact Or.inr right
  have admitA : eligible a ∨ isQZero x := by
    by_cases h : eligible a
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun hz => left ⟨h, hz⟩)
  have admitB : eligible b ∨ isQZero y := by
    by_cases h : eligible b
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun hz => right ⟨h, hz⟩)
  exact False.elim (excess (imDimLe_add (bound a x atA admitA) (bound b y atB admitB)))

/-- If one operand outside the eligible class cannot cover the excess, both
    physical source occurrences are charged. -/
theorem binary_two_charged_of_rank_excess {mem : Mem} {tag : Nat → QuadForm}
    {a b : Nat} {x y : Poly} {eligible : Nat → Prop} {free any : Nat}
    (atA : memGet mem a = some x) (atB : memGet mem b = some y)
    (boundFree : ∀ addr value, memGet mem addr = some value →
      (eligible addr ∨ isQZero value) → ImDimLe (tag addr) free)
    (boundAny : ∀ addr value, memGet mem addr = some value → ImDimLe (tag addr) any)
    (excess : ¬ ImDimLe (qAdd (tag a) (tag b)) (free + any)) :
    (¬ eligible a ∧ isQNonZero x) ∧ (¬ eligible b ∧ isQNonZero y) := by
  have denyA : ¬ (eligible a ∨ isQZero x) :=
    fun h => excess (imDimLe_add (boundFree a x atA h) (boundAny b y atB))
  have denyB : ¬ (eligible b ∨ isQZero y) := by
    intro h
    apply excess
    rw [Nat.add_comm]
    exact imDimLe_add (boundAny a x atA) (boundFree b y atB h)
  exact ⟨⟨fun h => denyA (Or.inl h), fun h => denyA (Or.inr h)⟩,
    ⟨fun h => denyB (Or.inl h), fun h => denyB (Or.inr h)⟩⟩

/-- The operands of a copy are subject to the same rank excess test. -/
theorem copy_charged_of_rank_excess {mem : Mem} {tag : Nat → QuadForm}
    {a : Nat} {x : Poly} {eligible : Nat → Prop} {cap : Nat → Nat}
    (atA : memGet mem a = some x)
    (bound : ∀ addr value, memGet mem addr = some value →
      (eligible addr ∨ isQZero value) → ImDimLe (tag addr) (cap addr))
    (excess : ¬ ImDimLe (tag a) (cap a)) :
    ¬ eligible a ∧ isQNonZero x := by
  exact ⟨fun h => excess (bound a x atA (Or.inl h)),
    fun h => excess (bound a x atA (Or.inr h))⟩

/-- A witness can use any epoch and any block at a given instruction. Select
    the instruction once even if several witnesses give the same charge. -/
def HasChargedPort (side : Nat → Bool) (gate : Mem × Inst) : Prop :=
  ∃ addr ∈ instSrcs gate.2, ∃ value,
    memGet gate.1 addr = some value ∧ side addr = true ∧ isQNonZero value

noncomputable def chargedPorts (side : Nat → Bool) (gate : Mem × Inst) : Nat := by
  classical
  exact (instSrcs gate.2).countP fun addr =>
    match memGet gate.1 addr with
    | none => false
    | some val => side addr && decide (isQNonZero val)

theorem chargedPorts_pos {side : Nat → Bool} {gate : Mem × Inst}
    (witness : HasChargedPort side gate) : 0 < chargedPorts side gate := by
  obtain ⟨addr, src, val, atAddr, inSide, nz⟩ := witness
  apply List.countP_pos_iff.mpr
  exact ⟨addr, src, by simp [atAddr, inSide, nz]⟩

/-- The bound sums over physical instruction occurrences. Distinct rank groups
    can charge the same instruction, so the mark is Boolean. -/
theorem count_charged_gates (side : Nat → Bool) (gates : List (Mem × Inst))
    (mark : Mem × Inst → Bool)
    (sound : ∀ gate ∈ gates, mark gate = true → HasChargedPort side gate) :
    gates.countP mark ≤ (gates.map (chargedPorts side)).sum := by
  induction gates with
  | nil => simp
  | cons gate rest ih =>
    have restBound := ih fun g hg => sound g (List.mem_cons_of_mem _ hg)
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    by_cases hit : mark gate = true
    · have one := chargedPorts_pos (sound gate (List.mem_cons_self ..) hit)
      simp only [hit, ite_true]
      omega
    · simp [hit]
      omega

/-- Operand snapshots follow the physical execution, including overwrites. -/
def operandSnapshots (mem : Mem) : List Inst → List (Mem × Inst)
  | [] => []
  | inst :: rest =>
    (mem, inst) :: match stepInst mem 0 inst with
      | none => []
      | some (next, _) => operandSnapshots next rest

theorem gate_rank_floor (side : Nat → Bool) (mem : Mem) (ops : List Inst)
    (mark : Mem × Inst → Bool)
    (sound : ∀ gate ∈ operandSnapshots mem ops, mark gate = true →
      HasChargedPort side gate) :
    (operandSnapshots mem ops).countP mark ≤
      ((operandSnapshots mem ops).map (chargedPorts side)).sum :=
  count_charged_gates side _ mark sound

private theorem high_ports_eq (threshold : Nat) (mem : Mem) (srcs : List Nat) :
    (srcs.countP fun addr =>
      match memGet mem addr with
      | none => false
      | some val => decide (threshold < addr) && @decide (isQNonZero val) (Classical.propDecidable _)) =
      readPredCount isQNonZero threshold mem srcs := by
  classical
  induction srcs with
  | nil => rfl
  | cons addr rest ih =>
    simp only [List.countP_cons, ih, readPredCount, sumList]
    cases read : memGet mem addr with
    | none => simp
    | some val =>
      by_cases above : threshold < addr <;> by_cases nz : isQNonZero val <;>
        simp [above, nz, b2n, Nat.add_comm]

theorem high_rank_floor (threshold : Nat) (mem : Mem) (ops : List Inst)
    (mark : Mem × Inst → Bool)
    (sound : ∀ gate ∈ operandSnapshots mem ops, mark gate = true →
      HasChargedPort (fun addr => decide (threshold < addr)) gate) :
    (operandSnapshots mem ops).countP mark ≤ traceCount isQNonZero threshold mem ops := by
  have count := gate_rank_floor (fun addr => decide (threshold < addr)) mem ops mark sound
  suffices eq : ((operandSnapshots mem ops).map
      (chargedPorts (fun addr => decide (threshold < addr)))).sum =
      traceCount isQNonZero threshold mem ops by
    exact eq ▸ count
  clear sound mark count
  induction ops generalizing mem with
  | nil => rfl
  | cons inst rest ih =>
    simp only [operandSnapshots, traceCount, List.map_cons, List.sum_cons, chargedPorts, high_ports_eq]
    cases step : stepInst mem 0 inst with
    | none => simp
    | some state =>
      obtain ⟨next, _⟩ := state
      rw [ih]

end Matmul4x4.Proofs.EpochResidualRanks
