import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.ResidualDual

open Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

abbrev EpochForm (n : Nat) := Fin n → QuadForm

def epochAdd {n : Nat} (x y : EpochForm n) : EpochForm n :=
  fun e => qAdd (x e) (y e)

def column {n : Nat} (q : EpochForm n) (ec : Fin n × Fin 32) : LinVec :=
  fun r => q ec.1 r ec.2

def columns {n : Nat} (panel : List (Fin 32)) (q : EpochForm n) : List LinVec :=
  ((List.finRange n).flatMap fun e => panel.map fun c => (e, c)).map (column q)

private theorem column_mem {n : Nat} {panel : List (Fin 32)}
    (q : EpochForm n) (e : Fin n) {c : Fin 32} (hc : c ∈ panel) :
    column q (e, c) ∈ columns panel q := by
  apply List.mem_map.mpr
  exact ⟨(e, c), List.mem_flatMap.mpr ⟨e, by simp,
    List.mem_map.mpr ⟨c, hc, rfl⟩⟩, rfl⟩

/-- The transpose of a stacked contraction map has one generating column
per epoch and selected coordinate. -/
def Covers {n : Nat} (panel : List (Fin 32)) (x y z : EpochForm n) : Prop :=
  ∀ (e : Fin n) (c : Fin 32), c ∈ panel →
    InSpan linXorMod (columns panel x ++ columns panel y) (column z (e, c))

theorem covers_add {n : Nat} (panel : List (Fin 32)) (x y : EpochForm n) :
    Covers panel x y (epochAdd x y) := by
  intro e c hc
  change InSpan linXorMod (columns panel x ++ columns panel y)
    (linXorMod.add (column x (e, c)) (column y (e, c)))
  exact inSpan_add linXorMod _
    (inSpan_mem linXorMod _ (List.mem_append_left _ (column_mem x e hc)))
    (inSpan_mem linXorMod _ (List.mem_append_right _ (column_mem y e hc)))

def Fits {n : Nat} (panel : List (Fin 32)) (x y z : EpochForm n) : Prop :=
  Covers panel x y z ∧ Covers panel y z x ∧ Covers panel z x y

theorem fits_add {n : Nat} (panel : List (Fin 32)) (x y : EpochForm n) :
    Fits panel x y (epochAdd x y) := by
  have hx : epochAdd y (epochAdd x y) = x := by
    funext e r c
    change bxor (y e r c) (bxor (x e r c) (y e r c)) = x e r c
    cases x e r c <;> cases y e r c <;> rfl
  have hy : epochAdd (epochAdd x y) x = y := by
    funext e r c
    change bxor (bxor (x e r c) (y e r c)) (x e r c) = y e r c
    cases x e r c <;> cases y e r c <;> rfl
  refine ⟨covers_add panel x y, ?_, ?_⟩
  · simpa only [hx] using covers_add panel y (epochAdd x y)
  · simpa only [hy] using covers_add panel (epochAdd x y) x

/-- One contraction separating a target column from the two operand
images rules out the whole pair. -/
theorem excludes_of_separator {n : Nat} {panel : List (Fin 32)} {x y z : EpochForm n}
    (f : LinVec → Bool) (fz : f linXorMod.zero = false)
    (fa : ∀ a b, f (linXorMod.add a b) = bxor (f a) (f b))
    (annihilates : ∀ w ∈ columns panel x ++ columns panel y, f w = false)
    {e : Fin n} {c : Fin 32} (hc : c ∈ panel)
    (separates : f (column z (e, c)) = true) :
    ¬ Fits panel x y z := by
  intro fit
  obtain ⟨mask, _, eq⟩ := fit.1 e c hc
  have h := eval_comb_false_of_all_false linXorMod _ f fz fa annihilates mask
  rw [eq, separates] at h
  contradiction

theorem same_address_cancels {n : Nat} (q : EpochForm n) :
    epochAdd q q = fun _ => qZero := by
  funext e r c
  change bxor (q e r c) (q e r c) = false
  cases q e r c <;> rfl

noncomputable def chargedCount (side : Nat → Prop) (mem : Mem) (srcs : List Nat) : Nat := by
  classical
  exact srcs.countP fun addr =>
    match memGet mem addr with
    | none => false
    | some val => decide (side addr ∧ isQNonZero val)

/-- A lower floor on all compatible resident pairs applies to the actual
operand occurrences. The same lemma applies to either side of a threshold. -/
theorem pair_floor {n : Nat} {mem : Mem} {tag : Nat → EpochForm n}
    {a b : Nat} {x y : Poly} {side : Nat → Prop} {floor : Nat}
    (atA : memGet mem a = some x) (atB : memGet mem b = some y)
    (panels : List (List (Fin 32)))
    (bound : ∀ u v x' y', memGet mem u = some x' → memGet mem v = some y' →
      (∀ panel ∈ panels, Fits panel (tag u) (tag v) (epochAdd (tag a) (tag b))) →
      floor ≤ chargedCount side mem [u, v]) :
    floor ≤ chargedCount side mem [a, b] :=
  bound a b x y atA atB (fun panel _ => fits_add panel (tag a) (tag b))

def SameImage {n : Nat} (panel : List (Fin 32)) (x y : EpochForm n) : Prop :=
  ∀ v : LinVec, InSpan linXorMod (columns panel x) v ↔ InSpan linXorMod (columns panel y) v

/-- A lower floor on compatible copy sources applies to the actual read. -/
theorem copy_floor {n : Nat} {mem : Mem} {tag : Nat → EpochForm n}
    {a : Nat} {x : Poly} {side : Nat → Prop} {floor : Nat}
    (atA : memGet mem a = some x)
    (panels : List (List (Fin 32)))
    (bound : ∀ u x', memGet mem u = some x' →
      (∀ panel ∈ panels, SameImage panel (tag u) (tag a)) →
      floor ≤ chargedCount side mem [u]) :
    floor ≤ chargedCount side mem [a] :=
  bound a x atA (fun _ _ _ => Iff.rfl)

noncomputable def suffixCount (side : Nat → Prop) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, i :: rest =>
    chargedCount side mem (instSrcs i) +
      match stepInst mem 0 i with
      | none => 0
      | some (next, _) => suffixCount side next rest

def readStates : Mem → List Inst → List (Mem × Inst)
  | _, [] => []
  | mem, i :: rest => (mem, i) ::
      match stepInst mem 0 i with
      | none => []
      | some (next, _) => readStates next rest

private theorem sum_floors (side : Nat → Prop) (steps : List (Mem × Inst))
    (floor : Mem × Inst → Nat)
    (valid : ∀ step ∈ steps, floor step ≤ chargedCount side step.1 (instSrcs step.2)) :
    (steps.map floor).sum ≤
      (steps.map fun (m, i) => chargedCount side m (instSrcs i)).sum := by
  induction steps with
  | nil => exact Nat.le_refl 0
  | cons head tail ih =>
    exact Nat.add_le_add (valid head (List.mem_cons_self ..))
      (ih fun step hs => valid step (List.mem_cons_of_mem head hs))

private theorem suffixCount_eq (side : Nat → Prop) (mem : Mem) (ops : List Inst) :
    suffixCount side mem ops =
      ((readStates mem ops).map fun (m, i) => chargedCount side m (instSrcs i)).sum := by
  induction ops generalizing mem with
  | nil => rfl
  | cons i rest ih =>
    simp only [suffixCount, readStates, List.map_cons, List.sum_cons]
    cases hs : stepInst mem 0 i with
    | none => rfl
    | some state =>
      obtain ⟨next, _⟩ := state
      exact congrArg (fun count => chargedCount side mem (instSrcs i) + count) (ih next)

/-- Each instruction contributes a single floor even if several residual
rank classes certify it. -/
theorem suffix_floor (side : Nat → Prop) (mem : Mem) (ops : List Inst)
    (floor : Mem × Inst → Nat)
    (valid : ∀ step ∈ readStates mem ops,
      floor step ≤ chargedCount side step.1 (instSrcs step.2)) :
    ((readStates mem ops).map floor).sum ≤ suffixCount side mem ops := by
  rw [suffixCount_eq]
  exact sum_floors side _ floor valid

private theorem chargedCount_high (threshold : Nat) (mem : Mem) (srcs : List Nat) :
    chargedCount (fun a => threshold < a) mem srcs =
      readPredCount isQNonZero threshold mem srcs := by
  classical
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    simp only [chargedCount, List.countP_cons] at ih ⊢
    simp only [readPredCount, sumList] at ih ⊢
    rw [ih]
    cases hm : memGet mem a with
    | none => simp
    | some value =>
      by_cases h : threshold < a ∧ isQNonZero value <;> simp [h, b2n, Nat.add_comm]

theorem suffixCount_high (threshold : Nat) (mem : Mem) (ops : List Inst) :
    suffixCount (fun a => threshold < a) mem ops = traceCount isQNonZero threshold mem ops := by
  induction ops generalizing mem with
  | nil => rfl
  | cons i rest ih =>
    simp only [suffixCount, traceCount, chargedCount_high]
    cases stepInst mem 0 i with
    | none => rfl
    | some state =>
      obtain ⟨next, _⟩ := state
      exact congrArg (fun count => readPredCount isQNonZero threshold mem (instSrcs i) + count)
        (ih next)

end Matmul4x4.Proofs.ResidualDual
