import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.OrderedResidency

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
      (bound : w ≤ 4 ∧ w ≤ u + v) (final : finalAllowed f w) :
      Step s (.add d a b) f (write s d w f)
  | sub {s d a b u v w f} (free : d ∉ s.occupied)
      (lhs : s.cells a = some u) (rhs : s.cells b = some v)
      (bound : w ≤ 4 ∧ w ≤ u + v) (final : finalAllowed f w) :
      Step s (.sub d a b) f (write s d w f)
  | mul {s d a b u v w f} (free : d ∉ s.occupied)
      (lhs : s.cells a = some u) (rhs : s.cells b = some v)
      (bound : w ≤ 1) (final : finalAllowed f w) :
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
      ⟨units_le_four _, ?_⟩ (last _ (memGet_memSet_eq ..))
    rw [qOfPoly_polyAdd]
    exact units_add_le _ _
  | sub d a b =>
    obtain ⟨u, v, hu, hv, rfl⟩ := stepInst_sub_inv h
    change d ∉ occupied at free
    change (∀ v, memGet (memSet m d _) d = some v → _) at last
    change Step _ (.sub d a b) f (project (memSet m d _) (if f then d :: occupied else occupied))
    rw [project_write]
    refine .sub free (project_read hu) (project_read hv)
      ⟨units_le_four _, ?_⟩ (last _ (memGet_memSet_eq ..))
    rw [qOfPoly_polySub]
    exact units_add_le _ _
  | mul d a b =>
    obtain ⟨u, v, w, hu, hv, hm, rfl⟩ := stepInst_mul_inv h
    change d ∉ occupied at free
    change (∀ v, memGet (memSet m d _) d = some v → _) at last
    change Step _ (.mul d a b) f (project (memSet m d _) (if f then d :: occupied else occupied))
    rw [project_write]
    refine .mul free (project_read hu) (project_read hv) (units_le_of_imDimLe ?_)
      (last _ (memGet_memSet_eq ..))
    rw [(polyMulChecked_props (deg a u hu) (deg b v hv) hm).2.2.1]
    exact imDimLe_wedge _ _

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

/-- A second relaxation forgets each tier's evictions except the cheapest
address, where a write necessarily replaces the unique resident. -/
def tierWrite (bounds : Nat → Nat) (d r : Nat) : Nat → Nat :=
  fun k => if k = addrCost d then
    if k = 1 then r else max r (bounds k)
  else bounds k

def tierStep (bounds : Nat → Nat) : Inst → Nat → Nat
  | .copy d a => tierWrite bounds d (bounds (addrCost a))
  | .add d a b | .sub d a b => tierWrite bounds d (min 4 (bounds (addrCost a) + bounds (addrCost b)))
  | .mul d _ _ => tierWrite bounds d 1

def tierScan (ops : List Inst) : Nat → Nat :=
  ops.foldl tierStep (fun _ => 0)

def Bounds (bounds : Nat → Nat) (s : State) : Prop :=
  ∀ a r, 0 < a → s.cells a = some r → r ≤ bounds (addrCost a)

private theorem address_one {a : Nat} (pos : 0 < a) (h : addrCost a = 1) : a = 1 := by
  apply Classical.byContradiction
  intro hn
  have hi := addrCost_gt_of_gt_sq (k := 1) (a := a) (by decide) (by omega)
  omega

private theorem bounds_write {s : State} {bounds : Nat → Nat} (hb : Bounds bounds s)
    {d r limit : Nat} {f : Bool} (hd : 0 < d) (hr : r ≤ limit) :
    Bounds (tierWrite bounds d limit) (write s d r f) := by
  intro a y ha hy
  by_cases he : a = d
  · subst a
    have hval : r = y := by simpa [write] using hy
    subst y
    unfold tierWrite
    rw [ite_eq_left rfl]
    split
    · exact hr
    · exact Nat.le_trans hr (Nat.le_max_left _ _)
  · have hcell : s.cells a = some y := by simpa [write, he] using hy
    have hold := hb a y ha hcell
    unfold tierWrite
    by_cases hk : addrCost a = addrCost d
    · rw [ite_eq_left hk]
      have hnot : addrCost a ≠ 1 := fun h1 =>
        he ((address_one ha h1).trans (address_one hd (hk.symm.trans h1)).symm)
      rw [ite_eq_right hnot]
      exact Nat.le_trans hold (Nat.le_max_right _ _)
    · rwa [ite_eq_right hk]

private theorem bounds_step {s t : State} {bounds : Nat → Nat} {i : Inst} {f : Bool}
    (hb : Bounds bounds s) (hs : Step s i f t)
    (dst : 0 < instDst i) (src : ∀ a ∈ instSrcs i, 0 < a) : Bounds (tierStep bounds i) t := by
  cases hs with
  | @copy d a u _ _ read _ =>
    exact bounds_write hb dst (hb a u (src a (by simp [instSrcs])) read)
  | @add d a b u v w _ _ lhs rhs limit _ =>
    have hu := hb a u (src a (by simp [instSrcs])) lhs
    have hv := hb b v (src b (by simp [instSrcs])) rhs
    exact bounds_write hb dst (Nat.le_min.mpr ⟨limit.1, by omega⟩)
  | @sub d a b u v w _ _ lhs rhs limit _ =>
    have hu := hb a u (src a (by simp [instSrcs])) lhs
    have hv := hb b v (src b (by simp [instSrcs])) rhs
    exact bounds_write hb dst (Nat.le_min.mpr ⟨limit.1, by omega⟩)
  | mul _ _ _ hu _ => exact bounds_write hb dst hu

theorem Trace.bounds {outs : List Nat} {s t : State} {ops : List Inst}
    (trace : Trace outs s ops t) {bounds : Nat → Nat} (hb : Bounds bounds s)
    (pos : ∀ i ∈ ops, 0 < instDst i ∧ ∀ a ∈ instSrcs i, 0 < a) :
    Bounds (ops.foldl tierStep bounds) t := by
  induction trace generalizing bounds with
  | nil => exact hb
  | @cons s m t i rest head tail ih =>
    have hp := pos i (by simp)
    exact ih (bounds_step hb head hp.1 hp.2) (fun j hj => pos j (.tail i hj))

private theorem run_dst_pos (ops : List Inst) {m t : Mem} {c c' : Nat}
    (run : runOps m c ops = some (t, c')) :
    ∀ i ∈ ops, 0 < instDst i := by
  induction ops generalizing m c with
  | nil => simp
  | cons head tail ih =>
    intro i hi
    simp only [runOps] at run
    cases h : stepInst m c head with
    | none => simp [h] at run
    | some pair =>
      obtain ⟨mid, cost⟩ := pair
      simp only [h] at run
      rcases List.mem_cons.mp hi with rfl | hm
      · exact (stepInst_srcs_pos h).1
      · exact ih run i hm

/-- Any tier skeleton finishing with a tier-one output must end with
a rank envelope of at least four there. -/
theorem tierScan_output (p : Program) (valid : ValidMatmul4x4 p) {a : Nat}
    (out : a ∈ p.outputs) : 4 ≤ tierScan p.ops (addrCost a) := by
  obtain ⟨terminal, finalSet, trace, exit⟩ := program_trace p valid
  obtain ⟨_, _, _, terminal', cost', run, collect⟩ := unpack_valid p valid
  have hpos := (collectOutputs_props p.outputs collect).2.1 a out
  have hi : Bounds (fun _ => 0) (project (p.inputs.zip (symbolicInputs 4)) []) := by
    intro k r _ hr
    cases h : memGet (p.inputs.zip (symbolicInputs 4)) k with
    | none => simp [project, h] at hr
    | some v =>
      have hz := (initMem_validDeg_and_qZero p.inputs k v h).2
      simp [project, h, (units_eq_zero _).mpr hz] at hr
      omega
  apply trace.bounds hi ?_ a 4 hpos (exit a out).2
  intro i hi
  exact ⟨run_dst_pos p.ops run i hi, runOps_srcs_pos p.ops run i hi⟩

/-- Twelve exits above address 4 fill all four cheap addresses. In that
branch the tier-one terminal guard is a necessary condition on the row. -/
theorem tierScan_of_twelve_high_exits (p : Program) (valid : ValidMatmul4x4 p)
    (high : countGt 4 p.outputs = 12) : 4 ≤ tierScan p.ops 1 := by
  obtain ⟨_, _, _, _, _, _, collect⟩ := unpack_valid p valid
  obtain ⟨hlen, hpos, hnd⟩ := noDup_outputs_of_valid collect
  let low := p.outputs.filter (fun a => decide (a ≤ 4))
  have split := length_eq_filter_le_add_countGt 4 p.outputs
  change p.outputs.length = low.length + countGt 4 p.outputs at split
  have lowLen : low.length = 4 := by omega
  have hone : 1 ∈ p.outputs := by
    apply Classical.byContradiction
    intro hn
    have hndLow : NoDup low := noDup_filter _ hnd
    have range (i : Nat) (hi : i < low.length) : 2 ≤ nthDef 1 low i ∧ nthDef 1 low i ≤ 4 := by
      have hm := nthDef_mem 1 low i hi
      obtain ⟨ha, h4⟩ := mem_filter_imp (fun a => decide (a ≤ 4)) hm
      have hp := hpos _ ha
      have hn' : nthDef 1 low i ≠ 1 := fun he => hn (he ▸ ha)
      exact ⟨by omega, of_decide_eq_true h4⟩
    have cap : low.length ≤ 3 := by
      apply inj_le 3 low.length (fun i => nthDef 1 low i - 2)
      · intro i hi
        obtain ⟨_, h⟩ := range i hi
        omega
      · intro i j hi hj he
        obtain ⟨h1, _⟩ := range i hi
        obtain ⟨h2, _⟩ := range j hj
        exact nthDef_inj_of_noDup 1 low hndLow i j hi hj (by omega)
    omega
  exact tierScan_output p valid hone

end Matmul4x4.Proofs.OrderedResidency
