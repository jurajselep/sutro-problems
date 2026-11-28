import Matmul4x4.Proofs.LoomisWhitney

/- The capped alternating-rank projection follows attempt 450. The finite
projection here adds presence and final masks, forgets unobserved write
destinations, and keeps alias cancellation and multiplication purity. -/

namespace Matmul4x4.Proofs.FiniteEventResidency

open Matmul4x4.Spec Algebra Pigeonhole SpaceTime TierDecomp LoomisWhitney Classical

/-- Rank in units of two, saturated at four. -/
noncomputable def units (q : QuadForm) : Nat :=
  if q = qZero then 0 else
  if ImDimLe q 2 then 1 else
  if ImDimLe q 4 then 2 else
  if ImDimLe q 6 then 3 else 4

theorem units_le_four (q : QuadForm) : units q ≤ 4 := by
  unfold units
  repeat (first | omega | split)

@[simp] theorem units_eq_zero (q : QuadForm) : units q = 0 ↔ q = qZero := by
  by_cases hz : q = qZero
  · simp [units, hz]
  by_cases h2 : ImDimLe q 2
  · simp [units, hz, h2]
  by_cases h4 : ImDimLe q 4
  · simp [units, hz, h2, h4]
  by_cases h6 : ImDimLe q 6 <;> simp [units, hz, h2, h4, h6]

private theorem imDimLe_zero_eq {q : QuadForm} (h : ImDimLe q 0) : q = qZero := by
  obtain ⟨gs, hlen, hs⟩ := h
  cases gs with
  | nil =>
    funext a b
    obtain ⟨k, _, hk⟩ := hs a
    change vZero = iota q a at hk
    exact (congrFun hk b).symm
  | cons g gs => simp at hlen

theorem units_le_of_imDimLe {q : QuadForm} {n : Nat}
    (h : ImDimLe q (2 * n)) : units q ≤ n := by
  by_cases hq : q = qZero
  · simp [units, hq]
  by_cases h4 : 4 ≤ n
  · exact Nat.le_trans (units_le_four q) h4
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · exact False.elim (hq (imDimLe_zero_eq h))
  · simp [units, hq, show ImDimLe q 2 from h]
  · simp only [units, ite_eq_right hq, ite_eq_left (show ImDimLe q 4 from h)]
    split <;> decide
  · simp only [units, ite_eq_right hq, ite_eq_left (show ImDimLe q 6 from h)]
    repeat (first | decide | split)

theorem imDimLe_of_units_lt_four {q : QuadForm} (h : units q < 4) :
    ImDimLe q (2 * units q) := by
  by_cases hz : q = qZero
  · subst q
    simpa [units] using imDimLe_zero
  by_cases h2 : ImDimLe q 2
  · simp [units, hz, h2]
  by_cases h4 : ImDimLe q 4
  · simp [units, hz, h2, h4]
  by_cases h6 : ImDimLe q 6
  · simp [units, hz, h2, h4, h6]
  · simp [units, hz, h2, h4, h6] at h

theorem units_add_le (q r : QuadForm) : units (qAdd q r) ≤ units q + units r := by
  by_cases h : 4 ≤ units q + units r
  · exact Nat.le_trans (units_le_four _) h
  have hs := imDimLe_add (imDimLe_of_units_lt_four (q := q) (by omega))
    (imDimLe_of_units_lt_four (q := r) (by omega))
  rw [← Nat.mul_add] at hs
  exact units_le_of_imDimLe hs

private theorem units_double (q : QuadForm) : units (qAdd q q) = 0 := by
  apply (units_eq_zero _).mpr
  funext a b
  exact bxor_self (q a b)

private theorem units_output (idx : Fin 16) :
    units (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) = 4 := by
  have hf := qOfPoly_expected (⟨idx.val / 4, by omega⟩ : Fin 4)
    (⟨idx.val % 4, by omega⟩ : Fin 4)
  have he : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod _ _
  have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
    simpa only [he, cOutIdx] using hf
  rw [hq]
  have h := units_le_four (cOutIdx idx)
  apply Classical.byContradiction
  intro hn
  have hi := imDimLe_of_units_lt_four (q := cOutIdx idx) (by omega)
  exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (by omega) hi)

/-- Only finitely many addresses occur in an execution. -/
structure State where
  cells : Nat → Option Nat
  occupied : List Nat

noncomputable def project (m : Mem) (occupied : List Nat) : State :=
  ⟨fun a => (memGet m a).map (fun v => units (qOfPoly v)), occupied⟩

def write (s : State) (a r : Nat) (permanent : Bool) : State :=
  ⟨fun b => if b = a then some r else s.cells b,
    if permanent then a :: s.occupied else s.occupied⟩

def finalAllowed (permanent : Bool) (r : Nat) : Prop :=
  permanent = true → r = 4

/-- Both operands sample the pre-write cells. The write evicts the old
destination and optionally makes the replacement permanent. -/
inductive Step : State → Inst → Bool → State → Prop
  | copy {s d a u f} (free : d ∉ s.occupied) (src : s.cells a = some u)
      (final : finalAllowed f u) : Step s (.copy d a) f (write s d u f)
  | add {s d a b u v w f} (free : d ∉ s.occupied)
      (lhs : s.cells a = some u) (rhs : s.cells b = some v)
      (bound : w ≤ 4 ∧ w ≤ u + v) (alias : a = b → w = 0) (final : finalAllowed f w) :
      Step s (.add d a b) f (write s d w f)
  | sub {s d a b u v w f} (free : d ∉ s.occupied)
      (lhs : s.cells a = some u) (rhs : s.cells b = some v)
      (bound : w ≤ 4 ∧ w ≤ u + v) (alias : a = b → w = 0) (final : finalAllowed f w) :
      Step s (.sub d a b) f (write s d w f)
  | mul {s d a b u v w f} (free : d ∉ s.occupied)
      (lhs : s.cells a = some u) (rhs : s.cells b = some v)
      (bound : w ≤ 1) (pure : w ≠ 0 → u = 0 ∧ v = 0) (final : finalAllowed f w) :
      Step s (.mul d a b) f (write s d w f)

private theorem project_write (m : Mem) (occupied : List Nat) (a : Nat) (v : Poly) (f : Bool) :
    project (memSet m a v) (if f then a :: occupied else occupied) =
      write (project m occupied) a (units (qOfPoly v)) f := by
  unfold project write
  congr 1
  funext b
  by_cases he : b = a
  · subst b
    simp [memGet_memSet_eq]
  · simp [he, memGet_memSet_ne _ _ he]

private theorem project_read {m : Mem} {occupied : List Nat} {a : Nat} {v : Poly}
    (h : memGet m a = some v) :
    (project m occupied).cells a = some (units (qOfPoly v)) := by
  simp [project, h]

theorem projected_zero_iff {m : Mem} {occupied : List Nat} {a : Nat} {v : Poly}
    (h : memGet m a = some v) :
    (project m occupied).cells a = some 0 ↔ qOfPoly v = qZero := by
  rw [project_read h, Option.some.injEq, units_eq_zero]

/-- Every successful concrete instruction projects to a rank transition. -/
theorem lift_step {m m' : Mem} {c c' : Nat} {i : Inst} {occupied : List Nat} {f : Bool}
    (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (free : instDst i ∉ occupied) (h : stepInst m c i = some (m', c'))
    (last : ∀ v, memGet m' (instDst i) = some v → finalAllowed f (units (qOfPoly v))) :
    Step (project m occupied) i f
      (project m' (if f then instDst i :: occupied else occupied)) := by
  cases i with
  | copy d a =>
    obtain ⟨v, hv, rfl⟩ := stepInst_copy_inv h
    change d ∉ occupied at free
    change (∀ v, memGet (memSet m d _) d = some v → _) at last
    change Step _ (.copy d a) f (project (memSet m d v) (if f then d :: occupied else occupied))
    rw [project_write]
    exact .copy free (project_read hv) (last _ (memGet_memSet_eq ..))
  | add d a b =>
    obtain ⟨u, v, hu, hv, rfl⟩ := stepInst_add_inv h
    change d ∉ occupied at free
    change (∀ v, memGet (memSet m d _) d = some v → _) at last
    change Step _ (.add d a b) f (project (memSet m d _) (if f then d :: occupied else occupied))
    rw [project_write]
    refine .add free (project_read hu) (project_read hv)
      ⟨units_le_four _, ?_⟩ ?_ (last _ (memGet_memSet_eq ..))
    · rw [qOfPoly_polyAdd]
      exact units_add_le _ _
    · intro hab
      subst b
      have huv : u = v := Option.some.inj (hu.symm.trans hv)
      subst v
      rw [qOfPoly_polyAdd]
      exact units_double _
  | sub d a b =>
    obtain ⟨u, v, hu, hv, rfl⟩ := stepInst_sub_inv h
    change d ∉ occupied at free
    change (∀ v, memGet (memSet m d _) d = some v → _) at last
    change Step _ (.sub d a b) f (project (memSet m d _) (if f then d :: occupied else occupied))
    rw [project_write]
    refine .sub free (project_read hu) (project_read hv)
      ⟨units_le_four _, ?_⟩ ?_ (last _ (memGet_memSet_eq ..))
    · rw [qOfPoly_polySub]
      exact units_add_le _ _
    · intro hab
      subst b
      have huv : u = v := Option.some.inj (hu.symm.trans hv)
      subst v
      rw [qOfPoly_polySub]
      exact units_double _
  | mul d a b =>
    obtain ⟨u, v, w, hu, hv, hm, rfl⟩ := stepInst_mul_inv h
    change d ∉ occupied at free
    change (∀ v, memGet (memSet m d _) d = some v → _) at last
    change Step _ (.mul d a b) f (project (memSet m d _) (if f then d :: occupied else occupied))
    rw [project_write]
    have hp := (polyMulChecked_props (deg a u hu) (deg b v hv) hm).2.2
    refine .mul free (project_read hu) (project_read hv) (units_le_of_imDimLe ?_) ?_
      (last _ (memGet_memSet_eq ..))
    · rw [hp.1]
      exact imDimLe_wedge _ _
    · intro hn
      have hz := hp.2 (fun he => hn ((units_eq_zero _).mpr he))
      exact ⟨(units_eq_zero _).mpr hz.1, (units_eq_zero _).mpr hz.2⟩

def finalFlag (outs : List Nat) (i : Inst) (rest : List Inst) : Bool :=
  outs.contains (instDst i) && !(rest.map instDst).contains (instDst i)

theorem finalFlag_iff {outs : List Nat} {i : Inst} {rest : List Inst} :
    finalFlag outs i rest = true ↔ instDst i ∈ outs ∧ instDst i ∉ rest.map instDst := by
  simp [finalFlag]

inductive Trace (outs : List Nat) : State → List Inst → State → Prop
  | nil {s} : Trace outs s [] s
  | cons {s m t i rest} (head : Step s i (finalFlag outs i rest) m)
      (tail : Trace outs m rest t) : Trace outs s (i :: rest) t

theorem step_occupied {s t : State} {i : Inst} {f : Bool} (h : Step s i f t) :
    t.occupied = (if f then instDst i :: s.occupied else s.occupied) := by
  cases h <;> rfl

/-- An already reserved address or an output written during the execution
is still reserved at the end. -/
theorem Trace.occupied_of_write {outs : List Nat} {s t : State} {ops : List Inst}
    (trace : Trace outs s ops t) {a : Nat} (ha : a ∈ outs)
    (used : a ∈ s.occupied ∨ a ∈ ops.map instDst) : a ∈ t.occupied := by
  induction trace with
  | nil => simpa using used
  | @cons s m t i rest head tail ih =>
    apply ih
    by_cases hs : a ∈ rest.map instDst
    · exact Or.inr hs
    · apply Or.inl
      rw [step_occupied head]
      rcases used with old | written
      · split <;> simp [old]
      · have he : a = instDst i := by simpa [hs] using written
        subst a
        rw [ite_eq_left (finalFlag_iff.mpr ⟨ha, hs⟩)]
        exact List.mem_cons_self

/-- Project a concrete execution while marking last output writes. The
terminal rank hypothesis establishes the guard at each such write. -/
theorem lift_run (outs : List Nat) (ops : List Inst)
    {m terminal : Mem} {cost cost' : Nat} {occupied : List Nat}
    (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (locked : ∀ a ∈ occupied, a ∉ ops.map instDst)
    (run : runOps m cost ops = some (terminal, cost'))
    (ready : ∀ a ∈ outs, ∀ v, memGet terminal a = some v → units (qOfPoly v) = 4) :
    ∃ finalSet, Trace outs (project m occupied) ops (project terminal finalSet) := by
  induction ops generalizing m cost occupied with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    exact ⟨occupied, .nil⟩
  | cons i rest ih =>
    simp only [runOps] at run
    cases hi : stepInst m cost i with
    | none => simp [hi] at run
    | some pair =>
      obtain ⟨mid, c⟩ := pair
      simp only [hi] at run
      let flag := finalFlag outs i rest
      have free : instDst i ∉ occupied := fun h => locked _ h (by simp)
      have guard (v : Poly) (hv : memGet mid (instDst i) = some v) :
          finalAllowed flag (units (qOfPoly v)) := by
        intro hf
        obtain ⟨ha, hn⟩ := finalFlag_iff.mp hf
        exact ready _ ha v ((runOps_not_dst_eq rest run hn).trans hv)
      have hstep := lift_step deg free hi (f := flag) guard
      let occupied' := if flag then instDst i :: occupied else occupied
      have hlocked : ∀ a ∈ occupied', a ∉ rest.map instDst := by
        intro a ha
        have old (h : a ∈ occupied) : a ∉ rest.map instDst := fun hr =>
          locked _ h (List.mem_cons_of_mem _ hr)
        by_cases hf : flag = true
        · change a ∈ (if flag then instDst i :: occupied else occupied) at ha
          rw [ite_eq_left hf] at ha
          rcases List.mem_cons.mp ha with he | hm
          · subst a
            exact (finalFlag_iff.mp hf).2
          · exact old hm
        · change a ∈ (if flag then instDst i :: occupied else occupied) at ha
          rw [ite_eq_right hf] at ha
          exact old ha
      obtain ⟨finalSet, tail⟩ := ih (stepInst_preserves_validDeg deg hi) hlocked run
      exact ⟨finalSet, .cons hstep tail⟩

/-- Every valid program yields an ordered trace and reads a permanent rank-four
cell for each of its listed exits. -/
theorem program_trace (p : Program) (valid : ValidMatmul4x4 p) :
    ∃ terminal finalSet,
      Trace p.outputs (project (p.inputs.zip (symbolicInputs 4)) []) p.ops
        (project terminal finalSet) ∧
      (∀ a ∈ p.outputs, a ∈ finalSet ∧ (project terminal finalSet).cells a = some 4) := by
  obtain ⟨_, _, _, terminal, cost, run, collect⟩ := unpack_valid p valid
  obtain ⟨len, _, get⟩ := collectOutputs_props p.outputs collect
  have outRead (a : Nat) (ha : a ∈ p.outputs) :
      ∃ v, memGet terminal a = some v ∧ units (qOfPoly v) = 4 := by
    obtain ⟨i, hi, rfl⟩ := exists_nthDef_of_mem 0 p.outputs ha
    have h16 : i < 16 := by simpa [len, expectedMatmulOutputs4_len] using hi
    exact ⟨_, get i hi, units_output ⟨i, h16⟩⟩
  have ready (a : Nat) (ha : a ∈ p.outputs) (v : Poly) (hv : memGet terminal a = some v) : units (qOfPoly v) = 4 := by
    obtain ⟨u, hu, hr⟩ := outRead a ha
    rw [hu, Option.some.injEq] at hv
    exact hv ▸ hr
  obtain ⟨finalSet, trace⟩ := lift_run p.outputs p.ops (occupied := [])
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
    (by simp) run ready
  refine ⟨terminal, finalSet, trace, ?_⟩
  intro a ha
  obtain ⟨v, hv, hr⟩ := outRead a ha
  have hread := project_read (occupied := finalSet) hv
  rw [hr] at hread
  refine ⟨trace.occupied_of_write ha (Or.inr ?_), hread⟩
  apply Classical.byContradiction
  intro hn
  have ini := (runOps_not_dst_eq p.ops run hn).symm.trans hv
  have hz := (initMem_validDeg_and_qZero p.inputs a v ini).2
  have hzero := (units_eq_zero _).mpr hz
  omega

/-- The finite machine observes only source and exit addresses. Other
destinations share a sink. Rank zero also represents an absent version. -/
structure FiniteState (n : Nat) where
  rank : Fin n → Fin 5
  sealed : Fin n → Bool
  present : Fin n → Bool

private theorem FiniteState.extensional {s t : FiniteState n}
    (h₁ : s.rank = t.rank) (h₂ : s.sealed = t.sealed) (h₃ : s.present = t.present) : s = t := by
  cases s; cases t; simp_all

def restrict (addr : Fin n → Nat) (s : State) : FiniteState n :=
  ⟨fun a => ⟨min 4 ((s.cells (addr a)).getD 0), by omega⟩,
    fun a => s.occupied.contains (addr a),
    fun a => (s.cells (addr a)).isSome⟩

def evict (s : FiniteState n) (d : Option (Fin n)) : FiniteState n :=
  ⟨(fun a => if d = some a then 0 else s.rank a), s.sealed,
    fun a => if d = some a then false else s.present a⟩

def install (s : FiniteState n) (d : Option (Fin n)) (r : Fin 5) (mark : Bool) :
    FiniteState n :=
  ⟨fun a => if d = some a then r else s.rank a,
    fun a => if d = some a ∧ mark = true then true else s.sealed a,
    fun a => if d = some a then true else s.present a⟩

inductive Kind where
  | copy | add | sub | mul
  deriving DecidableEq

def kindOf : Inst → Kind
  | .copy .. => .copy
  | .add .. => .add
  | .sub .. => .sub
  | .mul .. => .mul

def RankRule : Kind → List (Fin n × Fin 5) → Fin 5 → Prop
  | .copy, [(_, u)], r => r = u
  | .add, [(a, u), (b, v)], r | .sub, [(a, u), (b, v)], r =>
    r.val ≤ u.val + v.val ∧ (a = b → r.val = 0)
  | .mul, [(_, u), (_, v)], r => r.val ≤ 1 ∧ (r.val ≠ 0 → u.val = 0 ∧ v.val = 0)
  | _, _, _ => False

/-- Each port samples the same pre-eviction state, even with aliased ports.
Only the selected destination is cleared and then written. -/
def FiniteStep (s : FiniteState n) (op : Kind) (ports : List (Fin n))
    (d : Option (Fin n)) (mark : Bool) (t : FiniteState n) : Prop :=
  ∃ r : Fin 5,
    (∀ a ∈ ports, s.present a = true) ∧
    RankRule op (ports.map (fun a => (a, s.rank a))) r ∧
    (∀ a, d = some a → s.sealed a = false) ∧
    (mark = true → r.val = 4) ∧
    t = install (evict s d) d r mark

/-- The occupied subset gains precisely the marked destination, if observed. -/
theorem FiniteStep.sealed_after {s t : FiniteState n} {op : Kind} {ports : List (Fin n)}
    {d : Option (Fin n)} {mark : Bool}
    (h : FiniteStep s op ports d mark t) (a : Fin n) :
    t.sealed a = if d = some a ∧ mark = true then true else s.sealed a := by
  obtain ⟨r, _, _, _, _, rfl⟩ := h
  rfl

private theorem restrict_read {addr : Fin n → Nat} {s : State} {a : Fin n} {u : Nat}
    (h : s.cells (addr a) = some u) :
    (restrict addr s).rank a = ⟨min 4 u, by omega⟩ := by
  simp [restrict, h]

private theorem restrict_write {addr : Fin n → Nat} {d : Nat} {dst : Option (Fin n)}
    (hd : ∀ a, dst = some a ↔ addr a = d) :
    restrict addr (write s d r f) =
      install (evict (restrict addr s) dst) dst ⟨min 4 r, by omega⟩ f := by
  apply FiniteState.extensional
  · funext a
    by_cases ha : addr a = d
    · simp [restrict, write, install, ha, (hd a).mpr ha]
    · simp [restrict, write, install, evict, ha, mt (hd a).mp ha]
  · funext a
    by_cases ha : addr a = d <;> cases f <;>
      simp [restrict, write, install, evict, ha, hd a]
  · funext a
    by_cases ha : addr a = d <;> simp [restrict, write, install, evict, ha, hd a]

private theorem ports_single {addr : Fin n → Nat} {ports : List (Fin n)}
    (hp : ports.map addr = [a]) :
    ∃ x, ports = [x] ∧ addr x = a := by
  obtain ⟨x, rest, rfl, hx, ht⟩ := List.map_eq_cons_iff.mp hp
  obtain rfl := List.map_eq_nil_iff.mp ht
  exact ⟨x, rfl, hx⟩

private theorem ports_pair {addr : Fin n → Nat} {ports : List (Fin n)}
    (hp : ports.map addr = [a, b]) :
    ∃ x y, ports = [x, y] ∧ addr x = a ∧ addr y = b := by
  obtain ⟨x, rest, rfl, hx, ht⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨y, rfl, hy⟩ := ports_single ht
  exact ⟨x, y, rfl, hx, hy⟩

private theorem finite_binary (op : Kind) (hop : op = .add ∨ op = .sub)
    {addr : Fin n → Nat} {s : State} {dst : Option (Fin n)} {ports : List (Fin n)}
    {u v w a b d : Nat} {f : Bool}
    (hp : ports.map addr = [a, b]) (hd : ∀ j, dst = some j ↔ addr j = d)
    (free : ∀ j, dst = some j → (restrict addr s).sealed j = false)
    (lhs : s.cells a = some u) (rhs : s.cells b = some v) (bound : w ≤ u + v) (alias : a = b → w = 0)
    (final : finalAllowed f w) :
    FiniteStep (restrict addr s) op ports dst f (restrict addr (write s d w f)) := by
  obtain ⟨x, y, rfl, hx, hy⟩ := ports_pair hp
  refine ⟨⟨min 4 w, by omega⟩, ?_, ?_, free, ?_, restrict_write hd⟩
  · simp [restrict, hx, hy, lhs, rhs]
  · have lx := restrict_read (addr := addr) (a := x) (s := s) (hx ▸ lhs)
    have ly := restrict_read (addr := addr) (a := y) (s := s) (hy ▸ rhs)
    have ha (he : x = y) : min 4 w = 0 := by
      rw [alias (hx.symm.trans ((congrArg addr he).trans hy))]
      decide
    have hb : min 4 w ≤ min 4 u + min 4 v := by omega
    rcases hop with rfl | rfl <;>
      simpa only [List.map_cons, List.map_nil, lx, ly, RankRule] using And.intro hb ha
  · intro hf
    change min 4 w = 4
    rw [final hf]
    decide

theorem finite_of_step {addr : Fin n → Nat} {s t : State} {i : Inst} {mark : Bool}
    {dst : Option (Fin n)} {ports : List (Fin n)}
    (h : Step s i mark t) (hp : ports.map addr = instSrcs i)
    (hd : ∀ a, dst = some a ↔ addr a = instDst i) :
    FiniteStep (restrict addr s) (kindOf i) ports dst mark (restrict addr t) := by
  have unsealed (free : instDst i ∉ s.occupied) :
      ∀ a, dst = some a → (restrict addr s).sealed a = false := by
    intro a ha
    simp [restrict, (hd a).mp ha, free]
  cases h with
  | @copy d a u _ free src final =>
    obtain ⟨x, rfl, hx⟩ := ports_single hp
    refine ⟨⟨min 4 u, by omega⟩, ?_, ?_, unsealed free, ?_, restrict_write hd⟩
    · simp [restrict, hx, src]
    · simpa [kindOf, RankRule] using (restrict_read (addr := addr) (a := x) (s := s) (hx ▸ src)).symm
    · intro hf
      change min 4 u = 4
      rw [final hf]
      decide
  | add free lhs rhs bound alias final =>
    exact finite_binary .add (Or.inl rfl) hp hd (unsealed free) lhs rhs bound.2 alias final
  | sub free lhs rhs bound alias final =>
    exact finite_binary .sub (Or.inr rfl) hp hd (unsealed free) lhs rhs bound.2 alias final
  | @mul d a b u v w _ free lhs rhs bound pure final =>
    obtain ⟨x, y, rfl, hx, hy⟩ := ports_pair hp
    refine ⟨⟨min 4 w, by omega⟩, ?_, ?_, unsealed free, ?_, restrict_write hd⟩
    · simp [restrict, hx, hy, lhs, rhs]
    · have lx := restrict_read (addr := addr) (a := x) (s := s) (hx ▸ lhs)
      have ly := restrict_read (addr := addr) (a := y) (s := s) (hy ▸ rhs)
      simp only [kindOf, List.map_cons, List.map_nil, lx, ly, RankRule]
      constructor
      · change min 4 w ≤ 1
        omega
      · intro hn
        have hz := pure (by
          intro h
          subst w
          exact hn rfl)
        rcases hz with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    · intro hf
      change min 4 w = 4
      rw [final hf]
      decide

/-- A trace retains the exact ordered ports. Projecting a destination outside
the observation set to the sink changes neither the ports nor their charge. -/
inductive FiniteTrace (addr : Fin n → Nat) (idx : Nat → Option (Fin n))
    (outs : List Nat) : FiniteState n → List Inst → FiniteState n → Prop
  | nil {s} : FiniteTrace addr idx outs s [] s
  | cons {s m t i rest ports}
      (sources : ports.map addr = instSrcs i)
      (step : FiniteStep s (kindOf i) ports (idx (instDst i)) (finalFlag outs i rest) m)
      (tail : FiniteTrace addr idx outs m rest t) :
      FiniteTrace addr idx outs s (i :: rest) t

theorem finite_read_price {addr : Fin n → Nat} {i : Inst} {ports : List (Fin n)}
    (hp : ports.map addr = instSrcs i) :
    sumList (fun a => addrCost (addr a)) ports = instReadCost i := by
  rw [instReadCost_eq_sumList, ← hp]
  clear hp
  induction ports with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumList_cons]
    rw [ih]

private theorem ports_exist (addr : Fin n → Nat) (src : List Nat)
    (covered : ∀ a ∈ src, ∃ j, addr j = a) :
    ∃ ports : List (Fin n), ports.map addr = src := by
  induction src with
  | nil => exact ⟨[], rfl⟩
  | cons a rest ih =>
    obtain ⟨j, hj⟩ := covered a (List.mem_cons_self)
    obtain ⟨js, hjs⟩ := ih (fun a ha => covered a (List.mem_cons_of_mem _ ha))
    exact ⟨j :: js, by simp [hj, hjs]⟩

theorem Trace.restrict {outs : List Nat} {s t : State} {ops : List Inst}
    (h : Trace outs s ops t) {addr : Fin n → Nat} {idx : Nat → Option (Fin n)}
    (index : ∀ a j, idx a = some j ↔ addr j = a)
    (covered : ∀ i ∈ ops, ∀ a ∈ instSrcs i, ∃ j, addr j = a) :
    FiniteTrace addr idx outs (FiniteEventResidency.restrict addr s) ops
      (FiniteEventResidency.restrict addr t) := by
  induction h with
  | nil => exact .nil
  | @cons s mid t i rest head tail ih =>
    obtain ⟨ports, hp⟩ := ports_exist addr _ (covered i List.mem_cons_self)
    exact .cons hp (finite_of_step head hp (index _))
      (ih (fun j hj => covered j (List.mem_cons_of_mem _ hj)))

/-- Every valid program has an accepting finite trace when all reads and exits
are observed. At any step the mask marks precisely the observed last writes
already executed. In particular an exit is readable and sealed at termination. -/
theorem finite_program (p : Program) (valid : ValidMatmul4x4 p)
    (addr : Fin n → Nat) (idx : Nat → Option (Fin n))
    (index : ∀ a j, idx a = some j ↔ addr j = a)
    (sources : ∀ i ∈ p.ops, ∀ a ∈ instSrcs i, ∃ j, addr j = a)
    (outputs : ∀ a ∈ p.outputs, ∃ j, addr j = a) :
    ∃ t, FiniteTrace addr idx p.outputs
      (restrict addr (project (p.inputs.zip (symbolicInputs 4)) [])) p.ops t ∧
      ∀ a ∈ p.outputs, ∃ j, addr j = a ∧ t.present j = true ∧
        t.sealed j = true ∧ (t.rank j).val = 4 := by
  obtain ⟨terminal, occupied, htrace, hexit⟩ := program_trace p valid
  refine ⟨restrict addr (project terminal occupied), htrace.restrict index sources, ?_⟩
  intro a ha
  obtain ⟨j, hj⟩ := outputs a ha
  obtain ⟨hm, hr⟩ := hexit a ha
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · simp [restrict, hj, hr]
  · simpa [restrict, hj, project] using hm
  · change min 4 (((project terminal occupied).cells (addr j)).getD 0) = 4
    simp [hj, hr]

/-- For an observed successful read, the zero-rank test agrees exactly with
the concrete test used to classify quadratic operand ports. -/
theorem finite_zero_iff {addr : Fin n → Nat} {a : Fin n} {m : Mem}
    {occupied : List Nat} {v : Poly} (h : memGet m (addr a) = some v) :
    ((restrict addr (project m occupied)).rank a).val = 0 ↔ qOfPoly v = qZero := by
  rw [restrict_read (project_read h)]
  change min 4 (units (qOfPoly v)) = 0 ↔ _
  rw [Nat.min_eq_right (units_le_four _), units_eq_zero]

/-- The deterministic exact-address envelope used for the cheap first scan. -/
def envelopeStep (bounds : Nat → Nat) (i : Inst) : Nat → Nat :=
  let limit := match i with
    | .copy _ a => bounds a
    | .add _ a b | .sub _ a b => min 4 (bounds a + bounds b)
    | .mul .. => 1
  fun a => if a = instDst i then limit else bounds a

def envelope (ops : List Inst) : Nat → Nat :=
  ops.foldl envelopeStep (fun _ => 0)

def Bounded (bounds : Nat → Nat) (s : State) : Prop :=
  ∀ a r, s.cells a = some r → r ≤ bounds a

private theorem bounded_write {bounds : Nat → Nat} {s : State}
    {i : Inst} {r : Nat} {f : Bool}
    (before : Bounded bounds s) (lim : r ≤ envelopeStep bounds i (instDst i)) :
    Bounded (envelopeStep bounds i) (write s (instDst i) r f) := by
  intro a w hw
  by_cases ha : a = instDst i
  · subst a
    have hr : r = w := by simpa [write] using hw
    exact hr ▸ lim
  · have hs : s.cells a = some w := by simpa [write, ha] using hw
    simpa [envelopeStep, ha] using before a w hs

private theorem bounded_step {bounds : Nat → Nat} {s t : State} {i : Inst} {f : Bool}
    (before : Bounded bounds s) (h : Step s i f t) : Bounded (envelopeStep bounds i) t := by
  cases h with
  | copy free src final =>
    exact bounded_write before (by simpa [envelopeStep, instDst] using before _ _ src)
  | add free lhs rhs bound alias final =>
    apply bounded_write before
    have hl := before _ _ lhs
    have hr := before _ _ rhs
    simp only [envelopeStep, instDst, ite_true]
    omega
  | sub free lhs rhs bound alias final =>
    apply bounded_write before
    have hl := before _ _ lhs
    have hr := before _ _ rhs
    simp only [envelopeStep, instDst, ite_true]
    omega
  | mul free lhs rhs bound pure final =>
    exact bounded_write before (by simpa [envelopeStep, instDst] using bound)

theorem Trace.bounded {outs : List Nat} {s t : State} {ops : List Inst}
    (h : Trace outs s ops t) {bounds : Nat → Nat} (before : Bounded bounds s) :
    Bounded (ops.foldl envelopeStep bounds) t := by
  induction h generalizing bounds with
  | nil => exact before
  | cons head tail ih => exact ih (bounded_step before head)

theorem envelope_output (p : Program) (valid : ValidMatmul4x4 p) {a : Nat}
    (out : a ∈ p.outputs) : 4 ≤ envelope p.ops a := by
  obtain ⟨terminal, finalSet, trace, exit⟩ := program_trace p valid
  have initial : Bounded (fun _ => 0) (project (p.inputs.zip (symbolicInputs 4)) []) := by
    intro k r hr
    cases h : memGet (p.inputs.zip (symbolicInputs 4)) k with
    | none => simp [project, h] at hr
    | some v =>
      have hz := (initMem_validDeg_and_qZero p.inputs k v h).2
      simpa [project, h, (units_eq_zero _).mpr hz] using hr.symm
  exact trace.bounded initial a 4 (exit a out).2

end Matmul4x4.Proofs.FiniteEventResidency
