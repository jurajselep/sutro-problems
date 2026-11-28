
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
    simp only [snapshot, ite_eq_right_iff]
    simp only [hn, if_false]
    split <;> simp_all [quadFlag,isQNonZero,(initMem_validDeg_and_qZero p.inputs _ _ ‹_›).2]
  rw [hinit] at hpath
  refine ⟨events,_,hl,hpath,?_⟩
  intro k
  by_cases hk : k.val + 1 ∈ p.outputs
  · simp [snapshot,locked,hk]
  · simp only [snapshot,locked,hk, false_and, if_false, iff_false]
    split <;> decide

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

#print axioms valid_path
#print axioms exit_sound
#print axioms final_after_full
