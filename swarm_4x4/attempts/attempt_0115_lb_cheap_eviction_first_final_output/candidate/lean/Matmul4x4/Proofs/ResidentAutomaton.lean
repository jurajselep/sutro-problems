import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.ResidentAutomaton

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney
open Classical

inductive Cell where
  | free | quadratic | final
  deriving DecidableEq

abbrev State := Fin 4 → Cell

def Cell.hasQuad : Cell → Bool
  | .free => false
  | _ => true

/-- The state distinguishes each of the four physical cells. -/
def slot (a : Nat) : Option (Fin 4) :=
  if h : 1 ≤ a ∧ a ≤ 4 then some ⟨a - 1, by omega⟩ else none

def locked (outs : List Nat) (future : List Inst) (a : Nat) : Prop :=
  a ∈ outs ∧ a ∉ future.map instDst

noncomputable def quadFlag (v : Poly) : Bool := decide (isQNonZero v)

noncomputable def snapshot (outs : List Nat) (future : List Inst) (mem : Mem) : State :=
  fun k =>
    if locked outs future (k.val + 1) then .final
    else if (memGet mem (k.val + 1)).any quadFlag then .quadratic
    else .free

inductive Kind where | copy | add | mul
  deriving DecidableEq

def kind : Inst → Kind
  | .copy .. => .copy
  | .mul .. => .mul
  | _ => .add

inductive Source where
  | cheap (cell : Fin 4)
  | expensive (quadratic : Bool)
  deriving DecidableEq

def Source.quad (s : State) : Source → Bool
  | .cheap k => (s k).hasQuad
  | .expensive q => q

def Source.freshQuad (s : State) : Source → Prop
  | .cheap k => s k = .quadratic
  | .expensive q => q = true

def Calc : Kind → List Bool → Bool → Prop
  | .copy, [x], q => q = x
  | .add, [x,y], q => q = true → x = true ∨ y = true
  | .mul, [x,y], q => q = true → x = false ∧ y = false
  | _, _, _ => False

/-- Read all sources from the old state. A write evicts the old temporary
    at its destination or permanently locks that cell on its last write. -/
structure Step (old new : State) (k : Kind) (src : List Source)
    (dst : Option (Fin 4)) (q fin : Bool) : Prop where
  arithmetic : Calc k (src.map (Source.quad old)) q
  final_value : fin = true → q = true ∧ k ≠ .mul
  final_source : fin = true → ∃ a ∈ src, a.freshQuad old
  evict : ∀ i, dst = some i → old i ≠ .final
  write : ∀ i, new i = if dst = some i then
    (if fin then .final else if q then .quadratic else .free) else old i

private theorem get_final {p : Program} {f : Mem} {cf a : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (ha : a ∈ p.outputs) :
    ∃ idx : Fin 16, ∃ v, memGet f a = some v ∧ qOfPoly v = cOutIdx idx ∧
      nthDef 0 p.outputs idx.val = a := by
  obtain ⟨idx, hi, rfl⟩ := exists_nthDef_of_mem 0 p.outputs ha
  obtain ⟨hlen, _, ho⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  refine ⟨⟨idx, by omega⟩, _, ho idx hi, ?_, rfl⟩
  have he : idx = 4 * (idx / 4) + idx % 4 := by omega
  conv => lhs; rw [he]
  exact qOfPoly_expected ⟨idx / 4, by omega⟩ ⟨idx % 4, by omega⟩

private theorem get_locked {p : Program} {m f : Mem} {c cf a : Nat} {future : List Inst}
    (hr : runOps m c future = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (ha : locked p.outputs future a) :
    ∃ idx : Fin 16, ∃ v, memGet m a = some v ∧ qOfPoly v = cOutIdx idx ∧
      nthDef 0 p.outputs idx.val = a := by
  obtain ⟨idx,v,hv,hq,haidx⟩ := get_final hc ha.1
  rw [runOps_not_dst_eq future hr ha.2] at hv
  exact ⟨idx,v,hv,hq,haidx⟩

private theorem c_nonzero (idx : Fin 16) : cOutIdx idx ≠ qZero := by
  intro he
  apply cOutIdx_not_imDimLe_7 idx
  rw [he]
  exact imDimLe_mono (by decide) imDimLe_zero

private theorem slot_eq (a : Nat) (k : Fin 4) : slot a = some k ↔ a = k.val + 1 := by
  unfold slot
  split
  · rename_i h
    constructor
    · intro he
      have hh := congrArg Fin.val (Option.some.inj he)
      simp only at hh
      omega
    · intro he
      apply congrArg some
      apply Fin.ext
      change a - 1 = k.val
      omega
  · rename_i h
    have hk := k.isLt
    simp only [reduceCtorEq, false_iff]
    omega

noncomputable def source (mem : Mem) (a : Nat) : Source :=
  match slot a with
  | some k => .cheap k
  | none => .expensive ((memGet mem a).any quadFlag)

private theorem source_quad {p : Program} {m f : Mem} {c cf a : Nat} {future : List Inst}
    (hr : runOps m c future = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    {v : Poly} (hv : memGet m a = some v) :
    (source m a).quad (snapshot p.outputs future m) = quadFlag v := by
  unfold source
  split
  · rename_i k hk
    have he := (slot_eq a k).mp hk
    subst a
    by_cases hf : locked p.outputs future (k.val + 1)
    · obtain ⟨idx,w,hw,hq,_⟩ := get_locked hr hc hf
      rw [hv] at hw
      cases hw
      simp [Source.quad, snapshot, hf, Cell.hasQuad, quadFlag, isQNonZero, hq, c_nonzero]
    · simp [Source.quad, snapshot, hf, hv]
      cases quadFlag v <;> rfl
  · simp [Source.quad, hv]

private theorem output_pivot (i j : Fin 16) :
    evalCOutPivot j.val (cOutIdx i) = (i.val == j.val) := by
  have h := evalCOutPivot_cOutList i.val j.val i.isLt j.isLt
  unfold cOutList at h
  rwa [nthDef_finList_map qZero cOutIdx i] at h

private theorem fresh_of_pivot {p : Program} {m f : Mem} {c cf a : Nat}
    {i : Inst} {tail : List Inst} {idx : Fin 16} {v : Poly}
    (hr : runOps m c (i :: tail) = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hv : memGet m a = some v)
    (hd : nthDef 0 p.outputs idx.val = instDst i)
    (hbit : evalCOutPivot idx.val (qOfPoly v) = true) :
    (source m a).freshQuad (snapshot p.outputs (i :: tail) m) := by
  have hq : isQNonZero v := by
    intro h
    rw [h,evalCOutPivot_zero] at hbit
    contradiction
  unfold source
  split
  · rename_i k hk
    have he := (slot_eq a k).mp hk
    subst a
    have hn : ¬ locked p.outputs (i :: tail) (k.val + 1) := by
      intro hl
      obtain ⟨j,w,hw,hqw,hj⟩ := get_locked hr hc hl
      rw [hv] at hw
      cases hw
      rw [hqw, output_pivot] at hbit
      have hji : j = idx := Fin.ext (eq_of_beq hbit)
      subst j
      rw [hd] at hj
      exact hl.2 (by simp [← hj])
    simp [Source.freshQuad,snapshot,hn,hv,quadFlag,hq]
  · simp [Source.freshQuad,hv,quadFlag,hq]

/-- An output pivot cannot come from a different permanent output. -/
private theorem final_source_sound {p : Program} {m n f : Mem} {c d cf : Nat}
    {i : Inst} {tail : List Inst}
    (hs : stepInst m c i = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hn : kind i ≠ .mul)
    (hf : locked p.outputs tail (instDst i)) :
    ∃ a ∈ (instSrcs i).map (source m),
      a.freshQuad (snapshot p.outputs (i :: tail) m) := by
  obtain ⟨idx,w,hw,hq,haddr⟩ := get_locked ht hc hf
  have hr : runOps m c (i::tail) = some (f,cf) := by simpa only [runOps,hs] using ht
  have hp : evalCOutPivot idx.val (qOfPoly w) = true := by simp [hq,output_pivot]
  have finish {a : Nat} {v : Poly} (ha : a ∈ instSrcs i) (hv : memGet m a = some v)
      (hbit : evalCOutPivot idx.val (qOfPoly v) = true) :
      ∃ s ∈ (instSrcs i).map (source m),
        s.freshQuad (snapshot p.outputs (i :: tail) m) :=
    ⟨source m a, List.mem_map.mpr ⟨a,ha,rfl⟩, fresh_of_pivot hr hc hv haddr hbit⟩
  have splitBit {u v : Poly}
      (h : evalCOutPivot idx.val (qAdd (qOfPoly u) (qOfPoly v)) = true) :
      evalCOutPivot idx.val (qOfPoly u) = true ∨ evalCOutPivot idx.val (qOfPoly v) = true := by
    rw [evalCOutPivot_add] at h
    cases hx : evalCOutPivot idx.val (qOfPoly u) <;>
      cases hy : evalCOutPivot idx.val (qOfPoly v) <;> simp [hx,hy,bxor] at h ⊢
  cases i with
  | mul => exact False.elim (hn rfl)
  | copy dst s =>
    obtain ⟨v,hv,rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hw
    subst w
    exact finish (by simp [instSrcs]) hv hp
  | add dst s t =>
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_add_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hw
    subst w
    rw [qOfPoly_polyAdd] at hp
    rcases splitBit hp with hp | hp
    · exact finish (by simp [instSrcs]) hu hp
    · exact finish (by simp [instSrcs]) hv hp
  | sub dst s t =>
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hw
    subst w
    rw [qOfPoly_polySub] at hp
    rcases splitBit hp with hp | hp
    · exact finish (by simp [instSrcs]) hu hp
    · exact finish (by simp [instSrcs]) hv hp

private theorem calc_add (u v : Poly) :
    Calc .add [quadFlag u, quadFlag v] (quadFlag (polyAdd u v)) := by
  intro h
  apply Classical.byContradiction
  intro hn
  have hu : qOfPoly u = qZero := by
    apply Classical.byContradiction
    intro he
    exact hn (Or.inl (decide_eq_true he))
  have hv : qOfPoly v = qZero := by
    apply Classical.byContradiction
    intro he
    exact hn (Or.inr (decide_eq_true he))
  have hz : qAdd qZero qZero = qZero := by
    funext x y
    rfl
  have hh : qOfPoly (polyAdd u v) = qZero := by rw [qOfPoly_polyAdd,hu,hv,hz]
  exact (of_decide_eq_true h) hh

private theorem calc_sub (u v : Poly) :
    Calc .add [quadFlag u, quadFlag v] (quadFlag (polySub u v)) := by
  have h : quadFlag (polySub u v) = quadFlag (polyAdd u v) := by
    unfold quadFlag isQNonZero
    rw [qOfPoly_polySub, qOfPoly_polyAdd]
  rw [h]
  exact calc_add u v

private theorem event_value {p : Program} {m n f : Mem} {c d cf : Nat} {i : Inst} {tail : List Inst}
    (hs : stepInst m c i = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ v, memGet n (instDst i) = some v ∧
      Calc (kind i)
        ((instSrcs i).map (fun a => (source m a).quad (snapshot p.outputs (i::tail) m))) (quadFlag v) ∧
      (locked p.outputs tail (instDst i) → quadFlag v = true ∧ kind i ≠ .mul) := by
  have hr : runOps m c (i::tail) = some (f,cf) := by simpa only [runOps,hs] using ht
  have hread := fun {a v} (hv : memGet m a = some v) => source_quad hr hc hv
  have hfinal {v : Poly} (hv : memGet n (instDst i) = some v)
      (hl : locked p.outputs tail (instDst i)) : ∃ idx, qOfPoly v = cOutIdx idx := by
    obtain ⟨idx,w,hw,hq,_⟩ := get_locked ht hc hl
    rw [hv] at hw
    cases hw
    exact ⟨idx,hq⟩
  cases i with
  | copy dst src =>
    obtain ⟨v,hv,rfl⟩ := stepInst_copy_inv hs
    refine ⟨v, memGet_memSet_eq .., ?_, ?_⟩
    · simp [instSrcs, kind, hread hv, Calc]
    · intro hl
      obtain ⟨idx,hq⟩ := hfinal (memGet_memSet_eq ..) hl
      simp [quadFlag,isQNonZero,hq,c_nonzero,kind]
  | add dst s t =>
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_add_inv hs
    refine ⟨_, memGet_memSet_eq .., ?_, ?_⟩
    · simpa only [instSrcs, kind, List.map_cons, List.map_nil, hread hu, hread hv] using calc_add u v
    · intro hl
      obtain ⟨idx,hq⟩ := hfinal (memGet_memSet_eq ..) hl
      simp [quadFlag,isQNonZero,hq,c_nonzero,kind]
  | sub dst s t =>
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_sub_inv hs
    refine ⟨_, memGet_memSet_eq .., ?_, ?_⟩
    · simpa only [instSrcs, kind, List.map_cons, List.map_nil, hread hu, hread hv] using calc_sub u v
    · intro hl
      obtain ⟨idx,hq⟩ := hfinal (memGet_memSet_eq ..) hl
      simp [quadFlag,isQNonZero,hq,c_nonzero,kind]
  | mul dst s t =>
    obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv hs
    obtain ⟨_,_,hprod,hop⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw
    refine ⟨w, memGet_memSet_eq .., ?_, ?_⟩
    · simp only [instSrcs, kind, List.map_cons, List.map_nil, hread hu, hread hv, Calc, quadFlag]
      intro h
      have hq : isQNonZero w := of_decide_eq_true h
      obtain ⟨h1,h2⟩ := hop hq
      simp [isQNonZero,h1,h2]
    · intro hl
      obtain ⟨idx,hq⟩ := hfinal (memGet_memSet_eq ..) hl
      exact False.elim (cOutIdx_not_imDimLe_7 idx ((hprod.symm.trans hq) ▸
        imDimLe_mono (by decide) (imDimLe_wedge _ _)))

/-- Every concrete successful instruction in a valid suffix maps to a
    transition with its original operand order and destination. -/
theorem step_sound {p : Program} {m n f : Mem} {c d cf : Nat} {i : Inst} {tail : List Inst}
    (hs : stepInst m c i = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v) :
    Step (snapshot p.outputs (i::tail) m) (snapshot p.outputs tail n) (kind i)
      ((instSrcs i).map (source m)) (slot (instDst i))
      ((memGet n (instDst i)).any quadFlag) (decide (locked p.outputs tail (instDst i))) := by
  obtain ⟨v,hv,hcalc,hfin⟩ := event_value hs ht hc hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    rw [List.map_map]
    exact hcalc
  · intro hf
    rw [hv]
    exact hfin (of_decide_eq_true hf)
  · intro hf
    have hl : locked p.outputs tail (instDst i) := of_decide_eq_true hf
    exact final_source_sound hs ht hc (hfin hl).2 hl
  · intro k hk
    have he := (slot_eq _ _).mp hk
    have hl : ¬ locked p.outputs (i::tail) (k.val+1) := by simp [locked, ← he]
    simp [snapshot, hl]
    split <;> decide
  · intro k
    by_cases hk : slot (instDst i) = some k
    · have he := (slot_eq _ _).mp hk
      simp only [hk, ite_eq_left, snapshot, ← he, decide_eq_true_eq]
    · have hne : k.val+1 ≠ instDst i := fun h => hk ((slot_eq _ _).mpr h.symm)
      have hl : locked p.outputs (i::tail) (k.val+1) ↔ locked p.outputs tail (k.val+1) := by
        simp [locked, hne]
      simp [hk, snapshot, hl, stepInst_other_eq hs hne]


structure Event where
  kind : Kind
  sources : List Source
  dst : Option (Fin 4)
  quadratic : Bool
  final : Bool

inductive Path : State → List Event → State → Prop
  | nil (s : State) : Path s [] s
  | cons {old mid last : State} {e : Event} {tail : List Event} :
    Step old mid e.kind e.sources e.dst e.quadratic e.final →
    Path mid tail last → Path old (e :: tail) last

noncomputable def event (outs : List Nat) (i : Inst) (tail : List Inst) (m n : Mem) : Event :=
  ⟨kind i, (instSrcs i).map (source m), slot (instDst i),
    (memGet n (instDst i)).any quadFlag, decide (locked outs tail (instDst i))⟩

/-- A complete replay uses one transition per instruction, in trace order. -/
theorem path_sound {p : Program} {m f : Mem} {c cf : Nat} {ops : List Inst}
    (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ events, events.length = ops.length ∧
      Path (snapshot p.outputs ops m) events (snapshot p.outputs [] f) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact ⟨[],rfl,.nil _⟩
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some pair =>
      obtain ⟨n,d⟩ := pair
      rw [hs] at hr
      obtain ⟨events,hl,hpath⟩ := ih hr (stepInst_preserves_validDeg hd hs)
      exact ⟨event p.outputs i tail m n :: events, by simp [hl],
        .cons (step_sound hs hr hc hd) hpath⟩

/-- Final output reads are legal from the terminal mask, and expensive
    output reads are represented by the quadratic expensive source. -/
theorem exit_sound {p : Program} {f : Mem} {cf a : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (ha : a ∈ p.outputs) :
    (source f a).quad (snapshot p.outputs [] f) = true ∧
      ∀ k, slot a = some k → snapshot p.outputs [] f k = .final := by
  obtain ⟨idx,v,hv,hq,_⟩ := get_final hc ha
  constructor
  · rw [source_quad (future := []) (by rfl) hc hv]
    simp [quadFlag,isQNonZero,hq,c_nonzero]
  · intro k hk
    have he := (slot_eq a k).mp hk
    simp [snapshot,locked,← he,ha]

theorem valid_path (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ events last, events.length = p.ops.length ∧ Path (fun _ => .free) events last ∧
      (∀ k, last k = .final ↔ k.val + 1 ∈ p.outputs) := by
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  obtain ⟨events,hl,hpath⟩ := path_sound hr hc
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hinit : snapshot p.outputs p.ops (List.zip p.inputs (symbolicInputs 4)) = fun _ => .free := by
    funext k
    have hn : ¬ locked p.outputs p.ops (k.val + 1) := by
      intro ho
      obtain ⟨idx,v,hv,hq,_⟩ := get_locked hr hc ho
      exact c_nonzero idx (hq.symm.trans (initMem_validDeg_and_qZero p.inputs _ _ hv).2)
    cases hget : memGet (List.zip p.inputs (symbolicInputs 4)) (k.val + 1) with
    | none => simp [snapshot,hn,hget,Option.any]
    | some v =>
      have hz := (initMem_validDeg_and_qZero p.inputs _ _ hget).2
      simp [snapshot,hn,hget,Option.any,quadFlag,isQNonZero,hz]
  rw [hinit] at hpath
  refine ⟨events,_,hl,hpath,?_⟩
  intro k
  by_cases hk : k.val + 1 ∈ p.outputs
  · simp [snapshot,locked,hk]
  · simp only [snapshot,locked,hk, false_and, ite_false, iff_false]
    split <;> decide

/-- A final cell survives every later instruction in an abstract path. -/
theorem final_mask_monotone {old last : State} {events : List Event}
    (hp : Path old events last) (i : Fin 4) (hi : old i = .final) :
    last i = .final := by
  induction hp with
  | nil => exact hi
  | @cons old mid last e tail hs hp ih =>
    have hn : e.dst ≠ some i := fun hd => hs.evict i hd hi
    apply ih
    rw [hs.write i, ite_eq_right hn, hi]

/-- Once every physical cheap cell is final, a further finalization must
    spend an expensive quadratic read in that very instruction. -/
theorem final_after_full {old new : State} {k : Kind} {src : List Source}
    {dst : Option (Fin 4)} {q : Bool}
    (hs : Step old new k src dst q true) (hfull : ∀ i, old i = .final) :
    Source.expensive true ∈ src := by
  obtain ⟨a,ha,hq⟩ := hs.final_source rfl
  cases a with
  | cheap i => simp [Source.freshQuad,hfull] at hq
  | expensive b =>
    change b = true at hq
    subst b
    exact ha


/-- Summing the per-instruction charge across a suffix gives an additional
    chronology constraint for any row in which all four cheap outputs are final. -/
theorem suffix_final_charge {old last : State} {events : List Event}
    (hp : Path old events last) (hfull : ∀ i, old i = .final) :
    (events.filter Event.final).length ≤
      (events.map (fun e => (e.sources.filter (· == Source.expensive true)).length)).sum := by
  induction hp with
  | nil => simp
  | @cons old mid last e tail hs hp ih =>
    have hm (i : Fin 4) : mid i = .final := by
      have hn : e.dst ≠ some i := fun hd => hs.evict i hd (hfull i)
      rw [hs.write i, ite_eq_right hn, hfull i]
    have ht := ih hm
    cases hf : e.final with
    | false => simp [hf]; omega
    | true =>
      have hmem : Source.expensive true ∈ e.sources :=
        final_after_full (hf ▸ hs) hfull
      have hpos : 0 < (e.sources.filter (· == Source.expensive true)).length := by
        apply List.length_pos_of_mem (a := Source.expensive true)
        exact List.mem_filter.mpr ⟨hmem, by simp⟩
      simp [hf]
      omega


end Matmul4x4.Proofs.ResidentAutomaton
