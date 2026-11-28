import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.FinalSupport

open Matmul4x4.Spec Algebra SpaceTime TierDecomp Pigeonhole

/-- A word records the parity of use of each physical multiplication version. -/
abbrev Word := Nat → Bool

def empty : Word := fun _ => false
def toggle (u v : Word) : Word := fun j => u j ^^ v j
def singleton (i : Nat) : Word := fun j => decide (j = i)

def bounded (w : Word) (n : Nat) : Prop := ∀ j, n ≤ j → w j = false

/-- The newest multiplication receives the index equal to the old bank length. -/
def decode : List QuadForm → Word → QuadForm
  | [], _ => qZero
  | q :: bank, w => qAdd (if w bank.length then q else qZero) (decode bank w)

def weight : List QuadForm → Word → Nat
  | [], _ => 0
  | _ :: bank, w => (if w bank.length then 1 else 0) + weight bank w

private theorem decode_empty (bank : List QuadForm) : decode bank empty = qZero := by
  induction bank with
  | nil => rfl
  | cons q bank ih => rw [decode, ih]; rfl

private theorem decode_agree (bank : List QuadForm) {u v : Word}
    (h : ∀ j, j < bank.length → u j = v j) : decode bank u = decode bank v := by
  induction bank with
  | nil => rfl
  | cons q bank ih =>
    rw [decode, decode, h _ (by simp), ih (fun j hj => h j (by simp; omega))]

private theorem identity (a b c d e : Bool) :
    bxor (if a ^^ b then c else false) (bxor d e) =
      bxor (bxor (if a then c else false) d) (bxor (if b then c else false) e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem decode_toggle (bank : List QuadForm) (u v : Word) :
    decode bank (toggle u v) = qAdd (decode bank u) (decode bank v) := by
  induction bank with
  | nil => rfl
  | cons q bank ih =>
    simp only [decode, ih]
    funext x y
    have eval (bit : Bool) : (if bit then q else qZero) x y =
        (if bit then q x y else false) := by split <;> rfl
    simp only [qAdd]
    rw [eval (toggle u v bank.length), eval (u bank.length), eval (v bank.length)]
    exact identity _ _ _ _ _


private theorem decode_keep {q : QuadForm} {bank : List QuadForm} {w : Word}
    (h : bounded w bank.length) : decode (q :: bank) w = decode bank w := by
  rw [decode, h _ (Nat.le_refl _)]
  funext x y
  exact false_bxor _

private theorem decode_new (q : QuadForm) (bank : List QuadForm) :
    decode (q :: bank) (singleton bank.length) = q := by
  rw [decode, decode_agree bank (v := empty), decode_empty]
  · simp only [singleton, decide_true, ite_true]
    funext x y
    exact bxor_false _
  · intro j hj
    simp [singleton, empty, Nat.ne_of_lt hj]

theorem rank_le_weight (bank : List QuadForm) (w : Word)
    (h : ∀ q ∈ bank, ImDimLe q 2) : ImDimLe (decode bank w) (2 * weight bank w) := by
  induction bank with
  | nil => exact imDimLe_zero
  | cons q bank ih =>
    have hi := ih (fun r hr => h r (.tail _ hr))
    cases hb : w bank.length
    · simpa only [decode, weight, hb, Bool.false_eq_true, ite_false, Nat.zero_add] using
        imDimLe_add imDimLe_zero hi
    · simpa only [decode, weight, hb, ite_true, Nat.mul_add, Nat.mul_one] using
        imDimLe_add (h q (.head _)) hi

structure State where
  cells : Nat → Option Word
  bank : List QuadForm
  locked : List Nat

/-- Both read ports sample the old version. A write evicts just the destination.
The flag labels the last write to an exit and locks it after the replacement. -/
def write (s : State) (a : Nat) (w : Word) (bank : List QuadForm) (final : Bool) : State :=
  ⟨fun b => if b = a then some w else s.cells b, bank, if final then a :: s.locked else s.locked⟩

inductive Step : State → Inst → Bool → State → Prop
  | copy {s dst src w final} (openCell : dst ∉ s.locked) (read : s.cells src = some w) :
      Step s (.copy dst src) final (write s dst w s.bank final)
  | add {s dst a b u v final} (openCell : dst ∉ s.locked)
      (left : s.cells a = some u) (right : s.cells b = some v) :
      Step s (.add dst a b) final (write s dst (toggle u v) s.bank final)
  | sub {s dst a b u v final} (openCell : dst ∉ s.locked)
      (left : s.cells a = some u) (right : s.cells b = some v) :
      Step s (.sub dst a b) final (write s dst (toggle u v) s.bank final)
  | mul {s dst a b u v q final} (openCell : dst ∉ s.locked)
      (left : s.cells a = some u) (right : s.cells b = some v) (rank : ImDimLe q 2) :
      Step s (.mul dst a b) final (write s dst (singleton s.bank.length) (q :: s.bank) final)

def Represents (s : State) (mem : Mem) : Prop :=
  (∀ q ∈ s.bank, ImDimLe q 2) ∧
  (∀ a, (s.cells a).isSome = (memGet mem a).isSome) ∧
  (∀ a w v, s.cells a = some w → memGet mem a = some v →
    bounded w s.bank.length ∧ decode s.bank w = qOfPoly v)

def initial (mem : Mem) : State :=
  ⟨fun a => (memGet mem a).map (fun _ => empty), [], []⟩

theorem initial_represents (inputs : List Nat) :
    Represents (initial (inputs.zip (symbolicInputs 4))) (inputs.zip (symbolicInputs 4)) := by
  refine ⟨by simp [initial], ?_, ?_⟩
  · intro a
    simp [initial]
  · intro a w v hw hv
    simp only [initial, hv, Option.map_some, Option.some.injEq] at hw
    subst w
    exact ⟨fun _ _ => rfl, (initMem_validDeg_and_qZero inputs a v hv).2.symm⟩

private theorem get_word {s : State} {m : Mem} (h : Represents s m) {a : Nat} {v : Poly}
    (hv : memGet m a = some v) :
    ∃ w, s.cells a = some w ∧ bounded w s.bank.length ∧ decode s.bank w = qOfPoly v := by
  have hs := h.2.1 a
  rw [hv] at hs
  cases hw : s.cells a with
  | none => simp [hw] at hs
  | some w => exact ⟨w, rfl, h.2.2 a w v hw hv⟩

private theorem represents_write {s : State} {m : Mem} (h : Represents s m)
    (a : Nat) (w : Word) (v : Poly) (bank : List QuadForm) (final : Bool)
    (rank : ∀ q ∈ bank, ImDimLe q 2) (grow : s.bank.length ≤ bank.length)
    (keep : ∀ u, bounded u s.bank.length → decode bank u = decode s.bank u)
    (hw : bounded w bank.length) (hd : decode bank w = qOfPoly v) :
    Represents (write s a w bank final) (memSet m a v) := by
  refine ⟨rank, ?_, ?_⟩
  · intro b
    by_cases he : b = a
    · subst b
      simp [write, memGet_memSet_eq]
    · simpa [write, he, memGet_memSet_ne _ _ he] using h.2.1 b
  · intro b u p hu hp
    by_cases he : b = a
    · subst b
      have heq : w = u := by simpa [write] using hu
      rw [memGet_memSet_eq, Option.some.injEq] at hp
      subst u p
      exact ⟨hw, hd⟩
    · simp only [write, ite_eq_right he] at hu
      rw [memGet_memSet_ne _ _ he] at hp
      obtain ⟨hb, hd'⟩ := h.2.2 b u p hu hp
      exact ⟨fun j hj => hb j (Nat.le_trans grow hj), (keep u hb).trans hd'⟩

private theorem write_same_bank {s : State} {m : Mem} (h : Represents s m)
    (a : Nat) (w : Word) (v : Poly) (final : Bool)
    (hb : bounded w s.bank.length) (hd : decode s.bank w = qOfPoly v) :
    Represents (write s a w s.bank final) (memSet m a v) :=
  represents_write h a w v s.bank final h.1 (Nat.le_refl _) (fun _ _ => rfl) hb hd

private theorem bounded_toggle {u v : Word} {n : Nat} (hu : bounded u n) (hv : bounded v n) :
    bounded (toggle u v) n := by
  intro j hj
  simp [toggle, hu j hj, hv j hj]

/-- Every successful instruction admits an abstract read/evict/write transition. -/
theorem lift_step {s : State} {m m' : Mem} {cost cost' : Nat} {i : Inst}
    (h : Represents s m) (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (openCell : instDst i ∉ s.locked) (hi : stepInst m cost i = some (m', cost'))
    (final : Bool) :
    ∃ s', Step s i final s' ∧ Represents s' m' ∧
      s'.locked = (if final then instDst i :: s.locked else s.locked) := by
  cases i with
  | copy dst src =>
    obtain ⟨v, read, rfl⟩ := stepInst_copy_inv hi
    obtain ⟨w, hw, hb, hd⟩ := get_word h read
    exact ⟨_, .copy openCell hw, write_same_bank h dst w v final hb hd, rfl⟩
  | add dst a b =>
    obtain ⟨p, q, left, right, rfl⟩ := stepInst_add_inv hi
    obtain ⟨u, hu, hb, hd⟩ := get_word h left
    obtain ⟨v, hv, hb', hd'⟩ := get_word h right
    refine ⟨_, .add openCell hu hv, write_same_bank h dst _ _ final
      (bounded_toggle hb hb') ?_, rfl⟩
    rw [decode_toggle, hd, hd', qOfPoly_polyAdd]
  | sub dst a b =>
    obtain ⟨p, q, left, right, rfl⟩ := stepInst_sub_inv hi
    obtain ⟨u, hu, hb, hd⟩ := get_word h left
    obtain ⟨v, hv, hb', hd'⟩ := get_word h right
    refine ⟨_, .sub openCell hu hv, write_same_bank h dst _ _ final
      (bounded_toggle hb hb') ?_, rfl⟩
    rw [decode_toggle, hd, hd', qOfPoly_polySub]
  | mul dst a b =>
    obtain ⟨p, q, prod, left, right, hm, rfl⟩ := stepInst_mul_inv hi
    obtain ⟨u, hu, _, _⟩ := get_word h left
    obtain ⟨v, hv, _, _⟩ := get_word h right
    have hd := (polyMulChecked_props (deg a p left) (deg b q right) hm).2.2.1
    let w := wedge (lOfPoly p) (lOfPoly q)
    have rank : ImDimLe w 2 := imDimLe_wedge _ _
    refine ⟨_, .mul openCell hu hv rank, represents_write h dst _ _ _ final
      ?_ (by simp) (fun _ hb => decode_keep hb) ?_ ((decode_new w s.bank).trans hd.symm), rfl⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact rank
      · exact h.1 _ hr
    · intro j hj
      simp only [List.length_cons] at hj
      exact decide_eq_false (by omega)


/-- Mark an output address exactly at its last physical write. -/
def finalFlag (outs : List Nat) (i : Inst) (rest : List Inst) : Bool :=
  outs.contains (instDst i) && !(rest.map instDst).contains (instDst i)

private theorem flag_iff {outs : List Nat} {i : Inst} {rest : List Inst} :
    finalFlag outs i rest = true ↔ instDst i ∈ outs ∧ instDst i ∉ rest.map instDst := by
  simp [finalFlag]

inductive Trace (outs : List Nat) : State → List Inst → State → Prop
  | nil {s} : Trace outs s [] s
  | cons {s m t i rest} (head : Step s i (finalFlag outs i rest) m)
      (tail : Trace outs m rest t) : Trace outs s (i :: rest) t

private theorem step_locked {s t : State} {i : Inst} {f : Bool} (h : Step s i f t) :
    t.locked = (if f then instDst i :: s.locked else s.locked) := by
  cases h <;> rfl

theorem locked_of_write {outs : List Nat} {s t : State} {ops : List Inst}
    (trace : Trace outs s ops t) {a : Nat} (ha : a ∈ outs)
    (used : a ∈ s.locked ∨ a ∈ ops.map instDst) : a ∈ t.locked := by
  induction trace with
  | nil => simpa using used
  | @cons s m t i rest head tail ih =>
    apply ih
    by_cases hs : a ∈ rest.map instDst
    · exact Or.inr hs
    · apply Or.inl
      rw [step_locked head]
      rcases used with old | written
      · split <;> simp [old]
      · have he : a = instDst i := by simpa [hs] using written
        subst a
        rw [ite_eq_left (flag_iff.mpr ⟨ha, hs⟩)]
        exact List.mem_cons_self

/-- Along the concrete trace, addresses already marked final remain protected.
An exit still unmarked at the end keeps its starting polynomial. -/
theorem lift_run (outs : List Nat) (ops : List Inst)
    {s : State} {m t : Mem} {cost cost' : Nat}
    (rep : Represents s m) (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (locked : ∀ a ∈ s.locked, a ∉ ops.map instDst)
    (run : runOps m cost ops = some (t, cost')) :
    ∃ s', Trace outs s ops s' ∧ Represents s' t ∧
      ∀ a ∈ outs, a ∉ s'.locked → memGet t a = memGet m a := by
  induction ops generalizing s m cost with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    exact ⟨s, .nil, rep, fun _ _ _ => rfl⟩
  | cons i rest ih =>
    simp only [runOps] at run
    cases hi : stepInst m cost i with
    | none => simp [hi] at run
    | some pair =>
      obtain ⟨mid, c⟩ := pair
      simp only [hi] at run
      have openCell : instDst i ∉ s.locked := fun h => locked _ h (by simp)
      obtain ⟨sm, step, rm, mark⟩ := lift_step rep deg openCell hi (finalFlag outs i rest)
      have flag : ∀ a ∈ sm.locked, a ∉ rest.map instDst := by
        intro a ha
        have old (h : a ∈ s.locked) : a ∉ rest.map instDst := fun hrest =>
          locked _ h (List.mem_cons_of_mem _ hrest)
        by_cases hf : finalFlag outs i rest = true
        · rw [mark, ite_eq_left hf] at ha
          rcases List.mem_cons.mp ha with he | he
          · subst a
            exact (flag_iff.mp hf).2
          · exact old he
        · rw [mark, ite_eq_right hf] at ha
          exact old ha
      obtain ⟨sf, tail, rf, unchanged⟩ := ih rm (stepInst_preserves_validDeg deg hi) flag run
      refine ⟨sf, .cons step tail, rf, ?_⟩
      intro a ha hn
      rw [unchanged a ha hn]
      apply stepInst_other_eq hi
      intro he
      subst a
      exact hn (locked_of_write (.cons step tail) ha (Or.inr (by simp)))

def Ready (s : State) (a : Nat) : Prop :=
  ∃ w, s.cells a = some w ∧ 4 ≤ weight s.bank w ∧ bounded w s.bank.length

private theorem output_form (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have h := qOfPoly_expected (⟨idx.val / 4, by omega⟩ : Fin 4) (⟨idx.val % 4, by omega⟩ : Fin 4)
  have hi : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod _ _
  simpa only [hi, cOutIdx] using h

/-- Every valid program has an ordered trace whose protected exits have
at least four distinct odd-parity multiplication ancestors. -/
theorem program_trace (p : Program) (valid : ValidMatmul4x4 p) :
    ∃ s, Trace p.outputs (initial (p.inputs.zip (symbolicInputs 4))) p.ops s ∧
      (∀ a ∈ p.outputs, a ∈ s.locked ∧ Ready s a) := by
  obtain ⟨_, _, _, mem, cost, run, collect⟩ := unpack_valid p valid
  obtain ⟨s, tr, rep, unchanged⟩ := lift_run p.outputs p.ops (initial_represents p.inputs)
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1) (by simp [initial]) run
  obtain ⟨len, _, get⟩ := collectOutputs_props p.outputs collect
  refine ⟨s, tr, ?_⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := exists_nthDef_of_mem 0 p.outputs ha
  have i16 : i < 16 := by simpa [len, expectedMatmulOutputs4_len] using hi
  have hget := get i hi
  have hq := output_form ⟨i, i16⟩
  have noSmall := cOutIdx_not_imDimLe_7 ⟨i, i16⟩
  obtain ⟨w, hw, hb, hd⟩ := get_word rep hget
  refine ⟨?_, w, hw, ?_, hb⟩
  · apply Classical.byContradiction
    intro h
    rw [unchanged _ ha h] at hget
    have qinit := (initMem_validDeg_and_qZero p.inputs _ _ hget).2
    rw [hq] at qinit
    apply noSmall
    rw [qinit]
    exact imDimLe_mono (by decide) imDimLe_zero
  · apply Classical.byContradiction
    intro h
    have small := imDimLe_mono (show 2 * weight s.bank w ≤ 7 by omega)
      (rank_le_weight s.bank w rep.1)
    rw [hd, hq] at small
    exact noSmall small

def WellBounded (s : State) : Prop :=
  ∀ a w, s.cells a = some w → bounded w s.bank.length

private theorem write_bounded {s : State} (hs : WellBounded s)
    {dst : Nat} {w : Word} {bank : List QuadForm} {f : Bool}
    (le : s.bank.length ≤ bank.length) (hw : bounded w bank.length) :
    WellBounded (write s dst w bank f) := by
  intro a u hu
  by_cases h : a = dst
  · subst a
    have he : w = u := by simpa [write] using hu
    exact he ▸ hw
  · have hu' : s.cells a = some u := by simpa [write, h] using hu
    exact fun j hj => hs a u hu' j (Nat.le_trans le hj)

theorem Step.wellBounded {s t : State} {i : Inst} {f : Bool}
    (h : Step s i f t) (hs : WellBounded s) : WellBounded t := by
  cases h with
  | copy _ hr => exact write_bounded hs (Nat.le_refl _) (hs _ _ hr)
  | add _ hl hr =>
    exact write_bounded hs (Nat.le_refl _) (bounded_toggle (hs _ _ hl) (hs _ _ hr))
  | sub _ hl hr =>
    exact write_bounded hs (Nat.le_refl _) (bounded_toggle (hs _ _ hl) (hs _ _ hr))
  | mul =>
    apply write_bounded hs (by simp)
    intro j hj
    simp only [List.length_cons] at hj
    exact decide_eq_false (by omega)

private theorem write_ready_back {s : State} {a dst : Nat} {w : Word}
    {bank : List QuadForm} {f : Bool}
    (ha : a ≠ dst) (hs : WellBounded s)
    (same : ∀ u, bounded u s.bank.length → weight bank u = weight s.bank u)
    (hr : Ready (write s dst w bank f) a) : Ready s a := by
  obtain ⟨u, hu, hw, _⟩ := hr
  have hu' : s.cells a = some u := by simpa [write, ha] using hu
  have hb := hs a u hu'
  exact ⟨u, hu', (same u hb) ▸ hw, hb⟩

private theorem Step.ready_back {s t : State} {i : Inst} {f : Bool} {a : Nat}
    (h : Step s i f t) (hs : WellBounded s) (ha : a ∈ s.locked) (hr : Ready t a) :
    Ready s a := by
  have other {dst : Nat} (hc : dst ∉ s.locked) : a ≠ dst := by
    intro he
    exact hc (he ▸ ha)
  cases h with
  | copy hc => exact write_ready_back (other hc) hs (fun _ _ => rfl) hr
  | add hc => exact write_ready_back (other hc) hs (fun _ _ => rfl) hr
  | sub hc => exact write_ready_back (other hc) hs (fun _ _ => rfl) hr
  | mul hc =>
    apply write_ready_back (other hc) hs _ hr
    intro u hb
    simp [weight, hb _ (Nat.le_refl _)]

private theorem Trace.ready_back {outs : List Nat} {s t : State} {ops : List Inst} {a : Nat}
    (h : Trace outs s ops t) (hs : WellBounded s) (ha : a ∈ s.locked) (hr : Ready t a) :
    Ready s a := by
  induction h with
  | nil => exact hr
  | cons step _ ih =>
    apply step.ready_back hs ha
    apply ih (step.wellBounded hs) _ hr
    rw [step_locked step]
    split <;> simp [ha]

/-- The executable screen checks capacity at each permanent write. -/
inductive CheckedTrace (outs : List Nat) : State → List Inst → State → Prop
  | nil {s} : CheckedTrace outs s [] s
  | cons {s m t i rest} (head : Step s i (finalFlag outs i rest) m)
      (guard : finalFlag outs i rest = true → Ready m (instDst i))
      (tail : CheckedTrace outs m rest t) : CheckedTrace outs s (i :: rest) t

private theorem Trace.checked {outs : List Nat} {s t : State} {ops : List Inst}
    (trace : Trace outs s ops t) (hs : WellBounded s) (ready : ∀ a ∈ outs, Ready t a) :
    CheckedTrace outs s ops t := by
  induction trace with
  | nil => exact .nil
  | @cons s m t i rest head tail ih =>
    have hm := head.wellBounded hs
    refine .cons head (fun hf => tail.ready_back hm ?_ (ready _ (flag_iff.mp hf).1)) (ih hm ready)
    rw [step_locked head, ite_eq_left hf]
    exact List.mem_cons_self

theorem program_checked_trace (p : Program) (valid : ValidMatmul4x4 p) :
    ∃ s, CheckedTrace p.outputs (initial (p.inputs.zip (symbolicInputs 4))) p.ops s ∧
      ∀ a ∈ p.outputs, a ∈ s.locked ∧ Ready s a := by
  obtain ⟨s, trace, final⟩ := program_trace p valid
  refine ⟨s, trace.checked ?_ (fun a ha => (final a ha).2), final⟩
  intro a w hw
  cases he : memGet (p.inputs.zip (symbolicInputs 4)) a with
  | none => simp [initial, he] at hw
  | some v =>
    simp [initial, he] at hw
    subst w
    exact fun _ _ => rfl

theorem weight_toggle_le (bank : List QuadForm) (u v : Word) :
    weight bank (toggle u v) ≤ weight bank u + weight bank v := by
  induction bank with
  | nil => simp [weight]
  | cons q bank ih =>
    simp only [weight]
    have h (a b : Bool) :
        (if a ^^ b then 1 else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
      cases a <;> cases b <;> decide
    have step := h (u bank.length) (v bank.length)
    change (if toggle u v bank.length then 1 else 0) ≤ _ at step
    omega

private theorem weight_singleton_lt (bank : List QuadForm) (i : Nat) (hi : bank.length ≤ i) :
    weight bank (singleton i) = 0 := by
  induction bank with
  | nil => rfl
  | cons q bank ih =>
    simp only [List.length_cons] at hi
    simp [weight, singleton, show bank.length ≠ i by omega, ih (by omega)]

theorem weight_singleton (q : QuadForm) (bank : List QuadForm) :
    weight (q :: bank) (singleton bank.length) = 1 := by
  simp [weight, singleton, weight_singleton_lt bank bank.length (Nat.le_refl _)]

end Matmul4x4.Proofs.FinalSupport
