import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.DeadlineQuotient

open Classical Spec Algebra SpaceTime Pigeonhole TierDecomp LoomisWhitney
open DependencyPaths CutwidthM1 FourUse

/-- An additive invariant on the tracked addresses. Each step supplies the
    untracked reads and any new product written to a tracked address. -/
def Covered (tracked : Nat → Prop) (P : Poly → Prop) (m : Mem) : List Inst → Prop
  | [] => True
  | i :: rest =>
    (∀ a v, a ∈ instSrcs i → ¬ tracked a → memGet m a = some v → P v) ∧
    match stepInst m 0 i with
    | none => False
    | some (next, _) =>
      (match i with
        | .mul d _ _ => tracked d → ∀ v, memGet next d = some v → P v
        | _ => True) ∧ Covered tracked P next rest

theorem transport (tracked : Nat → Prop) (P : Poly → Prop)
    (ha : ∀ u v, P u → P v → P (polyAdd u v))
    (hs : ∀ u v, P u → P v → P (polySub u v))
    (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hstart : ∀ a v, tracked a → memGet m a = some v → P v)
    (hcover : Covered tracked P m ops) :
    ∀ a v, tracked a → memGet f a = some v → P v := by
  induction ops generalizing m c with
  | nil =>
    have eq : m = f := congrArg Prod.fst (Option.some.inj hr)
    subst f
    exact hstart
  | cons i rest ih =>
    simp only [runOps] at hr
    cases step : stepInst m c i with
    | none => simp [step] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [step] at hr
      obtain ⟨c0, hzero⟩ := stepInst_zero_of_some step
      simp only [Covered, hzero] at hcover
      obtain ⟨hreads, hmul, hrest⟩ := hcover
      apply ih hr _ hrest
      intro a v htracked hv
      by_cases hd : a = instDst i
      · subst a
        have hsrc : ∀ b w, b ∈ instSrcs i → memGet m b = some w → P w := by
          intro b w hb hw
          by_cases h : tracked b
          · exact hstart b w h hw
          · exact hreads b w hb h hw
        cases i with
        | copy d s =>
          obtain ⟨u, hu, rfl⟩ := stepInst_copy_inv step
          simp [instDst, memGet_memSet_eq] at hv
          subst v
          exact hsrc s u (by simp [instSrcs]) hu
        | add d s t =>
          obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv step
          simp [instDst, memGet_memSet_eq] at hv
          subst v
          exact ha u w (hsrc s u (by simp [instSrcs]) hu)
            (hsrc t w (by simp [instSrcs]) hw)
        | sub d s t =>
          obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv step
          simp [instDst, memGet_memSet_eq] at hv
          subst v
          exact hs u w (hsrc s u (by simp [instSrcs]) hu)
            (hsrc t w (by simp [instSrcs]) hw)
        | mul d s t => exact hmul htracked v hv
      · exact hstart a v htracked ((stepInst_other_eq step hd).symm ▸ hv)

private noncomputable def paidAt (S : Nat) (m : Mem) : List Nat → List QuadForm
  | [] => []
  | a :: rest =>
    match memGet m a with
    | none => paidAt S m rest
    | some v =>
      if S < a ∧ isQNonZero v then qOfPoly v :: paidAt S m rest else paidAt S m rest

private theorem length_paidAt (S : Nat) (m : Mem) (srcs : List Nat) :
    (paidAt S m srcs).length = readPredCount isQNonZero S m srcs := by
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    simp only [paidAt, readPredCount, sumList_cons] at *
    cases h : memGet m a with
    | none => simp [ih]
    | some v =>
      by_cases hp : S < a ∧ isQNonZero v <;> simp [hp, ih, b2n, Nat.add_comm]

private theorem mem_paidAt {S : Nat} {m : Mem} {srcs : List Nat} {a : Nat} {v : Poly}
    (ha : a ∈ srcs) (hv : memGet m a = some v) (hp : S < a ∧ isQNonZero v) :
    qOfPoly v ∈ paidAt S m srcs := by
  induction srcs with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with hb | hb
    · subst b
      simp [paidAt, hv, hp]
    · have hm := ih hb
      cases h : memGet m b with
      | none => simpa [paidAt, h] using hm
      | some u =>
        by_cases hc : S < b ∧ isQNonZero u <;> simp [paidAt, h, hc, hm]

/-- One generator per physical instruction read of a nonzero quadratic above S. -/
noncomputable def paidForms (S : Nat) (m : Mem) : List Inst → List QuadForm
  | [] => []
  | i :: rest => paidAt S m (instSrcs i) ++
    match stepInst m 0 i with
    | none => []
    | some (next, _) => paidForms S next rest

theorem length_paidForms (S : Nat) (m : Mem) (ops : List Inst) :
    (paidForms S m ops).length = traceCount isQNonZero S m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [paidForms, traceCount, List.length_append, length_paidAt]
    cases h : stepInst m 0 i with
    | none => simp
    | some pair => simp [ih]

/-- Every product at an eligible destination is killed by the projection. -/
def ProductsKilled (eligible : Nat → Prop) (kills : Poly → Prop)
    (m : Mem) : List Inst → Prop
  | [] => True
  | i :: rest =>
    match stepInst m 0 i with
    | none => False
    | some (next, _) =>
      (match i with
        | .mul d _ _ => eligible d → ∀ v, memGet next d = some v → kills v
        | _ => True) ∧ ProductsKilled eligible kills next rest

private theorem paid_cover (S : Nat) (project : QuadForm → Nat → Bool)
    (hz : project qZero = portSpace.zero) (m : Mem) (ops : List Inst)
    (hprod : ProductsKilled (· ≤ S) (fun v => project (qOfPoly v) = portSpace.zero) m ops)
    (gs : List (Nat → Bool)) (hgs : (paidForms S m ops).map project ⊆ gs) :
    Covered (· ≤ S) (fun v => InSpan portSpace gs (project (qOfPoly v))) m ops := by
  induction ops generalizing m with
  | nil => trivial
  | cons i rest ih =>
    simp only [Covered]
    constructor
    · intro a v ha hnot hv
      by_cases hq : isQNonZero v
      · apply inSpan_mem portSpace gs
        apply hgs
        apply List.mem_map.mpr
        exact ⟨_, List.mem_append_left _ (mem_paidAt ha hv ⟨by omega, hq⟩), rfl⟩
      · have hzero : qOfPoly v = qZero := by simpa [isQNonZero] using hq
        rw [hzero, hz]
        exact inSpan_zero portSpace gs
    · cases step : stepInst m 0 i with
      | none => simp [ProductsKilled, step] at hprod
      | some pair =>
        obtain ⟨next, cn⟩ := pair
        simp only [ProductsKilled, step] at hprod
        constructor
        · cases i with
          | mul d s t =>
            intro hd v hv
            rw [hprod.1 hd v hv]
            exact inSpan_zero portSpace gs
          | copy | add | sub => trivial
        · apply ih next hprod.2
          intro q hq
          apply hgs
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
          apply List.mem_map.mpr
          exact ⟨w, by simpa only [paidForms, step] using List.mem_append_right (paidAt S m (instSrcs i)) hw, rfl⟩

private theorem products_gate (eligible : Nat → Prop) (Q : Poly → Prop)
    (pre rest : List Inst) (i : Inst) {m m₁ m₂ : Mem} {c c₁ c₂ : Nat}
    (hprod : ProductsKilled eligible Q m (pre ++ i :: rest))
    (hr : runOps m c pre = some (m₁, c₁))
    (hs : stepInst m₁ c₁ i = some (m₂, c₂))
    (hmul : isMulInst i = true) (hd : eligible (instDst i))
    {v : Poly} (hv : memGet m₂ (instDst i) = some v) : Q v := by
  induction pre generalizing m c with
  | nil =>
    have he : m = m₁ ∧ c = c₁ := by simpa [runOps] using hr
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨c0, hstep⟩ := stepInst_zero_of_some hs
    simp only [List.nil_append, ProductsKilled, hstep] at hprod
    cases i <;> cases hmul
    exact hprod.1 hd v hv
  | cons j pre ih =>
    simp only [runOps] at hr
    cases step : stepInst m c j with
    | none => simp [step] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [step] at hr
      obtain ⟨c0, hstep⟩ := stepInst_zero_of_some step
      simp only [List.cons_append, ProductsKilled, hstep] at hprod
      exact ih hprod.2 hr

/-- The output quotient kills cheap starting values, window products written
    cheaply, suffix products, and the explicitly credited high end values.
    Identity pivots in this quotient lower-bound the window's high reads. -/
theorem window_read_bound (S : Nat) (window suffix : List Inst)
    (project : QuadForm → Nat → Bool)
    (hz : project qZero = portSpace.zero)
    (ha : ∀ x y, project (qAdd x y) = portSpace.add (project x) (project y))
    {m mid f : Mem} {c cm cf : Nat}
    (hw : runOps m c window = some (mid, cm))
    (hf : runOps mid cm suffix = some (f, cf))
    (hstart : ∀ a v, a ≤ S → memGet m a = some v → project (qOfPoly v) = portSpace.zero)
    (outs : List Nat)
    (hhigh : ∀ a ∈ liveAt suffix outs, ∀ v, S < a → memGet mid a = some v → project (qOfPoly v) = portSpace.zero)
    (hwin : ProductsKilled (· ≤ S) (fun v => project (qOfPoly v) = portSpace.zero) m window)
    (hafter : ProductsKilled (fun _ => True) (fun v => project (qOfPoly v) = portSpace.zero) mid suffix)
    (pivots : List (Nat → Bool))
    (hpiv : ∀ i j, i < pivots.length → j < pivots.length →
      nthDef portSpace.zero pivots i j = (i == j))
    (hd : ∀ w ∈ pivots, ∃ a ∈ outs, ∃ v, memGet f a = some v ∧ w = project (qOfPoly v)) :
    pivots.length ≤ traceCount isQNonZero S m window := by
  let gs := (paidForms S m window).map project
  let P := fun v => InSpan portSpace gs (project (qOfPoly v))
  have zero_mem : ∀ v, project (qOfPoly v) = portSpace.zero → P v := by
    intro v hv
    change InSpan portSpace gs (project (qOfPoly v))
    rw [hv]
    exact inSpan_zero portSpace gs
  have add_closed : ∀ u v, P u → P v → P (polyAdd u v) := by
    intro u v hu hv
    change InSpan portSpace gs (project (qOfPoly (polyAdd u v)))
    rw [qOfPoly_polyAdd, ha]
    exact inSpan_add portSpace gs hu hv
  have sub_closed : ∀ u v, P u → P v → P (polySub u v) := by
    intro u v hu hv
    change InSpan portSpace gs (project (qOfPoly (polySub u v)))
    rw [qOfPoly_polySub, ha]
    exact inSpan_add portSpace gs hu hv
  have mid_low := transport (· ≤ S) P add_closed sub_closed window hw
    (fun a v ha hv => zero_mem v (hstart a v ha hv))
    (paid_cover S project hz m window hwin gs (fun _ h => h))
  have final := (replay_ports (fun v => project (qOfPoly v))
    (fun u v => by rw [qOfPoly_polyAdd, ha])
    (fun u v => by rw [qOfPoly_polySub, ha])
    [] gs (by simp) suffix outs hf (by
      intro pre i rest m₁ m₂ c₁ c₂ eq hr hs hmul v hv
      subst suffix
      change InSpan portSpace [] (project (qOfPoly v))
      rw [products_gate _ _ pre rest i hafter hr hs hmul trivial hv]
      exact inSpan_zero portSpace []) (by
      intro a hlive v hv
      by_cases h : a ≤ S
      · exact mid_low a v h hv
      · exact zero_mem v (hhigh a hlive v (by omega) hv))).1
  have bound := pivots_le_length portSpace gs pivots (fun j w => w j)
    (fun _ => rfl) (fun _ _ _ => rfl) hpiv (by
      intro w hwmem
      obtain ⟨a, ha, v, hv, rfl⟩ := hd w hwmem
      exact final a ha v hv)
  simpa [gs, length_paidForms] using bound

/-- Adjacent certified windows spend disjoint read occurrences. A gap can
    be represented by a window certified with a zero lower bound. -/
theorem add_window_bounds (S n₁ n₂ : Nat) (first second : List Inst)
    {m mid f : Mem} {c cm cf : Nat}
    (hw : runOps m c first = some (mid, cm))
    (hf : runOps mid cm second = some (f, cf))
    (h₁ : n₁ ≤ traceCount isQNonZero S m first)
    (h₂ : n₂ ≤ traceCount isQNonZero S mid second) :
    n₁ + n₂ ≤ traceCount isQNonZero S m (first ++ second) := by
  rw [traceCount_append isQNonZero S first second hw hf]
  exact Nat.add_le_add h₁ h₂

end Matmul4x4.Proofs.DeadlineQuotient
