import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.ResidualImage

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

abbrev EpochRow (n : Nat) := Fin n → LinVec
abbrev EpochForm (n : Nat) := Fin n → QuadForm

def epochRowMod (n : Nat) : XorMod (EpochRow n) where
  zero := fun _ => vZero
  add x y := fun e => vAdd (x e) (y e)
  add_zero x := by funext e; exact linXorMod.add_zero (x e)
  zero_add x := by funext e; exact linXorMod.zero_add (x e)
  add_comm x y := by funext e; exact linXorMod.add_comm (x e) (y e)
  add_assoc x y z := by funext e; exact linXorMod.add_assoc (x e) (y e) (z e)
  add_self x := by funext e; exact linXorMod.add_self (x e)

def stackRow {n : Nat} (panel : LinVec) (q : EpochForm n) (r : Fin 32) : EpochRow n :=
  fun e c => panel c && q e r c

def epochAdd {n : Nat} (a b : EpochForm n) : EpochForm n :=
  fun e => qAdd (a e) (b e)

theorem stackRow_add {n : Nat} (panel : LinVec) (a b : EpochForm n) (r : Fin 32) :
    stackRow panel (epochAdd a b) r =
      (epochRowMod n).add (stackRow panel a r) (stackRow panel b r) := by
  funext e c
  change (panel c && bxor (a e r c) (b e r c)) =
    bxor (panel c && a e r c) (panel c && b e r c)
  cases panel c <;> rfl

def stackRowsOn {n : Nat} (panel : LinVec) (directions : List (Fin 32))
    (q : EpochForm n) : List (EpochRow n) :=
  directions.map (stackRow panel q)

def stackRows {n : Nat} (panel : LinVec) (q : EpochForm n) : List (EpochRow n) :=
  stackRowsOn panel (List.finRange 32) q

/-- The joint epoch image lies in the sum of the projected operand images,
    including when both sides use the same restricted contraction directions. -/
theorem image_add_on {n : Nat} (panel : LinVec) (a b : EpochForm n)
    {directions : List (Fin 32)} {r : Fin 32} (hr : r ∈ directions) :
    InSpan (epochRowMod n) (stackRowsOn panel directions a ++ stackRowsOn panel directions b)
      (stackRow panel (epochAdd a b) r) := by
  rw [stackRow_add]
  apply inSpan_add
  · apply inSpan_mem
    exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · apply inSpan_mem
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem image_add {n : Nat} (panel : LinVec) (a b : EpochForm n) (r : Fin 32) :
    InSpan (epochRowMod n) (stackRows panel a ++ stackRows panel b)
      (stackRow panel (epochAdd a b) r) :=
  image_add_on panel a b (directions := List.finRange 32) (by simp)

theorem image_cyclic {n : Nat} (panel : LinVec) {a b c : EpochForm n}
    (h : epochAdd a b = c) (r : Fin 32) :
    InSpan (epochRowMod n) (stackRows panel a ++ stackRows panel b) (stackRow panel c r) ∧
    InSpan (epochRowMod n) (stackRows panel b ++ stackRows panel c) (stackRow panel a r) ∧
    InSpan (epochRowMod n) (stackRows panel c ++ stackRows panel a) (stackRow panel b r) := by
  subst c
  have left : epochAdd b (epochAdd a b) = a := by
    funext e i j
    change bxor (b e i j) (bxor (a e i j) (b e i j)) = a e i j
    cases a e i j <;> cases b e i j <;> rfl
  have right : epochAdd (epochAdd a b) a = b := by
    funext e i j
    change bxor (bxor (a e i j) (b e i j)) (a e i j) = b e i j
    cases a e i j <;> cases b e i j <;> rfl
  refine ⟨image_add panel a b r, ?_, ?_⟩
  · simpa only [left] using image_add panel b (epochAdd a b) r
  · simpa only [right] using image_add panel (epochAdd a b) a r

def Covers {n : Nat} (panel : LinVec) (x y z : EpochForm n) : Prop :=
  ∀ r, InSpan (epochRowMod n) (stackRows panel x ++ stackRows panel y) (stackRow panel z r)

private theorem covers_comm {n : Nat} {panel : LinVec} {x y z : EpochForm n}
    (h : Covers panel x y z) : Covers panel y x z := by
  intro r
  apply inSpan_mono _ _ (v := stackRow panel z r) _ (h r)
  intro row member
  exact inSpan_mem _ _ (List.mem_append.mpr ((List.mem_append.mp member).symm))

def Fits {n : Nat} (panel : LinVec) (x y z : EpochForm n) : Prop :=
  Covers panel x y z ∧ Covers panel y z x ∧ Covers panel z x y

theorem fits_add {n : Nat} (panel : LinVec) (x y : EpochForm n) :
    Fits panel x y (epochAdd x y) :=
  ⟨fun r => (image_cyclic panel rfl r).1,
    fun r => (image_cyclic panel rfl r).2.1,
    fun r => (image_cyclic panel rfl r).2.2⟩

theorem fits_swap {n : Nat} {panel : LinVec} {x y z : EpochForm n}
    (h : Fits panel x y z) : Fits panel y x z :=
  ⟨covers_comm h.1, covers_comm h.2.2, covers_comm h.2.1⟩

/-- A separator against all pairs eligible on the uncharged side forces a
    charged physical read. Zero physical wedges are treated as uncharged even
    when their individual epoch tags are nonzero. -/
theorem one_charged {n : Nat} {panel : LinVec} {mem : Mem} {tag : Nat → EpochForm n}
    {a b : Nat} {x y : Poly} {side : Nat → Prop}
    (atA : memGet mem a = some x) (atB : memGet mem b = some y)
    (excludes : ∀ u v x' y', memGet mem u = some x' → memGet mem v = some y' →
      (¬ side u ∨ isQZero x') → (¬ side v ∨ isQZero y') →
      ¬ Fits panel (tag u) (tag v) (epochAdd (tag a) (tag b))) :
    (side a ∧ isQNonZero x) ∨ (side b ∧ isQNonZero y) := by
  classical
  apply Classical.byContradiction
  intro neither
  have eligible (u : Nat) (z : Poly) (h : ¬ (side u ∧ isQNonZero z)) :
      ¬ side u ∨ isQZero z := by
    by_cases hs : side u
    · exact Or.inr (Classical.byContradiction fun nz => h ⟨hs, nz⟩)
    · exact Or.inl hs
  exact excludes a b x y atA atB (eligible a x (neither ∘ Or.inl))
    (eligible b y (neither ∘ Or.inr)) (fits_add panel (tag a) (tag b))

/-- If the target image cannot come from any pair with even one uncharged
    operand, both operand occurrences are charged. -/
theorem two_charged {n : Nat} {panel : LinVec} {mem : Mem} {tag : Nat → EpochForm n}
    {a b : Nat} {x y : Poly} {side : Nat → Prop}
    (atA : memGet mem a = some x) (atB : memGet mem b = some y)
    (excludes : ∀ u v x' y', memGet mem u = some x' → memGet mem v = some y' →
      (¬ side u ∨ isQZero x') →
      ¬ Fits panel (tag u) (tag v) (epochAdd (tag a) (tag b))) :
    (side a ∧ isQNonZero x) ∧ (side b ∧ isQNonZero y) := by
  have first := fun h => excludes a b x y atA atB h (fits_add panel (tag a) (tag b))
  have second := fun h => excludes b a y x atB atA h
    (fits_swap (fits_add panel (tag a) (tag b)))
  exact ⟨⟨Classical.byContradiction fun h => first (Or.inl h), fun h => first (Or.inr h)⟩,
    ⟨Classical.byContradiction fun h => second (Or.inl h), fun h => second (Or.inr h)⟩⟩

def SameImage {n : Nat} (panel : LinVec) (x y : EpochForm n) : Prop :=
  (∀ r, InSpan (epochRowMod n) (stackRows panel x) (stackRow panel y r)) ∧
  (∀ r, InSpan (epochRowMod n) (stackRows panel y) (stackRow panel x r))

private theorem sameImage_self {n : Nat} (panel : LinVec) (x : EpochForm n) :
    SameImage panel x x := by
  have go : ∀ r, InSpan (epochRowMod n) (stackRows panel x) (stackRow panel x r) := by
    intro r
    apply inSpan_mem
    exact List.mem_map.mpr ⟨r, by simp, rfl⟩
  exact ⟨go, go⟩

/-- A copy must preserve the projected image. A separator against all
    uncharged resident versions therefore forces a charged operand. -/
theorem copy_charged {n : Nat} {panel : LinVec} {mem : Mem} {tag : Nat → EpochForm n}
    {a : Nat} {x : Poly} {side : Nat → Prop} (atA : memGet mem a = some x)
    (excludes : ∀ u z, memGet mem u = some z → (¬ side u ∨ isQZero z) →
      ¬ SameImage panel (tag u) (tag a)) :
    side a ∧ isQNonZero x := by
  have impossible := fun h => excludes a x atA h (sameImage_self panel (tag a))
  exact ⟨Classical.byContradiction fun h => impossible (Or.inl h),
    fun h => impossible (Or.inr h)⟩

/-- A cheap or expensive count is over operand occurrences, so the conclusion
    also covers two reads from the same physical address. -/
noncomputable def portCount (side : Nat → Prop) (mem : Mem) (srcs : List Nat) : Nat := by
  classical
  exact srcs.countP fun addr =>
    match memGet mem addr with
    | none => false
    | some val => decide (side addr ∧ isQNonZero val)

theorem portCount_pair {side : Nat → Prop} {mem : Mem} {a b : Nat} {x y : Poly}
    (atA : memGet mem a = some x) (atB : memGet mem b = some y) :
    ((side a ∧ isQNonZero x) ∨ (side b ∧ isQNonZero y) →
        1 ≤ portCount side mem [a, b]) ∧
    ((side a ∧ isQNonZero x) ∧ (side b ∧ isQNonZero y) →
        2 ≤ portCount side mem [a, b]) := by
  classical
  constructor
  · rintro (h | h)
    · simp [portCount, atA, atB, h, List.countP_cons]
    · simp [portCount, atA, atB, h, List.countP_cons]
  · rintro ⟨ha, hb⟩
    simp [portCount, atA, atB, ha, hb]

private theorem portCount_high (threshold : Nat) (mem : Mem) (srcs : List Nat) :
    portCount (fun a => threshold < a) mem srcs =
      readPredCount isQNonZero threshold mem srcs := by
  classical
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    simp only [portCount, List.countP_cons] at ih ⊢
    simp only [readPredCount, sumList] at ih ⊢
    rw [ih]
    cases hm : memGet mem a with
    | none => simp
    | some value =>
      by_cases h : threshold < a ∧ isQNonZero value <;>
        simp [h, b2n, Nat.add_comm]

noncomputable def tracePortCount (side : Nat → Prop) (mem : Mem) : List Inst → Nat
  | [] => 0
  | inst :: rest =>
    portCount side mem (instSrcs inst) +
    match stepInst mem 0 inst with
    | none => 0
    | some (next, _) => tracePortCount side next rest

theorem tracePortCount_high (threshold : Nat) (mem : Mem) (ops : List Inst) :
    tracePortCount (fun a => threshold < a) mem ops =
      traceCount isQNonZero threshold mem ops := by
  induction ops generalizing mem with
  | nil => rfl
  | cons inst rest ih =>
    simp only [tracePortCount, traceCount, portCount_high]
    cases hs : stepInst mem 0 inst with
    | none => rfl
    | some state =>
      obtain ⟨next, _⟩ := state
      exact congrArg (fun count => readPredCount isQNonZero threshold mem (instSrcs inst) + count)
        (ih next)

def snapshots (mem : Mem) : List Inst → List (Mem × Inst)
  | [] => []
  | inst :: rest =>
    (mem, inst) :: match stepInst mem 0 inst with
      | none => []
      | some (next, _) => snapshots next rest

private theorem snapshots_ports (side : Nat → Prop) (mem : Mem) (ops : List Inst) :
    ((snapshots mem ops).map (fun (m, i) => portCount side m (instSrcs i))).sum =
      tracePortCount side mem ops := by
  induction ops generalizing mem with
  | nil => rfl
  | cons inst rest ih =>
    simp only [snapshots, tracePortCount, List.map_cons, List.sum_cons]
    cases stepInst mem 0 inst with
    | none => rfl
    | some state =>
      obtain ⟨next, _⟩ := state
      rw [ih]

private theorem sum_floor (side : Nat → Prop) (gates : List (Mem × Inst))
    (mark : Mem × Inst → Nat)
    (sound : ∀ gate ∈ gates, mark gate ≤ portCount side gate.1 (instSrcs gate.2)) :
    (gates.map mark).sum ≤
      (gates.map (fun (m, i) => portCount side m (instSrcs i))).sum := by
  induction gates with
  | nil => exact Nat.le_refl 0
  | cons gate rest ih =>
    exact Nat.add_le_add
      (sound gate (List.mem_cons_self ..))
      (ih fun x hx => sound x (List.mem_cons_of_mem gate hx))

/-- Sum one certified floor per physical instruction for either side of the
    threshold. Multiple rank classes may witness the same operand occurrence. -/
theorem trace_floor (side : Nat → Prop) (mem : Mem) (ops : List Inst)
    (mark : Mem × Inst → Nat)
    (sound : ∀ gate ∈ snapshots mem ops, mark gate ≤ portCount side gate.1 (instSrcs gate.2)) :
    ((snapshots mem ops).map mark).sum ≤ tracePortCount side mem ops := by
  rw [← snapshots_ports]
  exact sum_floor side _ mark sound

end Matmul4x4.Proofs.ResidualImage
