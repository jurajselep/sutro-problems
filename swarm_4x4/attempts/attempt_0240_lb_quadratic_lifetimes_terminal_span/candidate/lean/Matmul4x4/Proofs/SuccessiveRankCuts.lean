import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.SuccessiveRankCuts

open Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse LoomisWhitney
open CutwidthM1 DependencyPaths

/-- A generating list for the projected useful versions at an instruction boundary. -/
noncomputable def liveValues (project : Poly → Nat → Bool) (m : Mem)
    (ops : List Inst) (outs : List Nat) : List (Nat → Bool) :=
  (liveTau ops outs).map (fun a => project ((memGet m a).getD []))

private theorem liveAt_singleton_subset {i : Inst} {tail : List Inst} {outs : List Nat}
    {a : Nat} (ha : a ∈ liveAt [i] (liveTau tail outs)) :
    a ∈ liveAt (i :: tail) outs := by
  rcases List.mem_append.mp ha with hs | ho
  · apply mem_liveAt_of_src
    simpa [readBeforeWrite] using hs
  · obtain ⟨hl, hd⟩ := mem_filter_imp _ ho
    have hne : a ≠ instDst i := by
      intro he
      exact (of_decide_eq_true hd) (by simp [he])
    exact mem_liveAt_of_ne_dst tail outs ((mem_dedupNat _).mp hl) hne

/-- A useful-version span can acquire only the fresh contribution of a
    multiplication whose destination actually reaches a later read or exit. -/
theorem step_live_span (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (tail : List Inst) (outs : List Nat) {i : Inst} {m next : Mem} {c cn : Nat}
    (hs : stepInst m c i = some (next,cn)) (seeds : List (Nat → Bool))
    (hm : isMulInst i = true → instDst i ∈ liveTau tail outs →
      InSpan portSpace seeds (project ((memGet next (instDst i)).getD []))) :
    ∀ w ∈ liveValues project next tail outs,
      InSpan portSpace (liveValues project m (i :: tail) outs ++ seeds) w := by
  let gs := liveValues project m (i :: tail) outs ++ seeds
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  by_cases he : a = instDst i
  · subst a
    obtain ⟨hf, _⟩ := replay_ports project hadd hsub seeds gs
      (fun _ h => List.mem_append_right _ h) [i] (liveTau tail outs)
      (m := m) (f := next) (c := c) (cf := cn) (by simp [runOps, hs])
      (by
        intro pre j rest m₁ m₂ c₁ c₂ he hr hstep hmul v hv
        cases pre with
        | cons k pre =>
          simp at he
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rw [hs, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          simpa [hv] using hm hmul ha)
      (by
        intro a ha v hv
        apply inSpan_mem portSpace gs
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr (liveAt_singleton_subset ha),
          by simp [hv]⟩)
    cases hv : memGet next (instDst i) with
    | none => simpa [hv, hz] using inSpan_zero portSpace gs
    | some v => simpa [hv] using hf (instDst i) ha v hv
  · rw [stepInst_other_eq hs he]
    apply inSpan_mem portSpace gs
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr
      (mem_liveAt_of_ne_dst tail outs ((mem_dedupNat _).mp ha) he), rfl⟩

/-- Any peak in useful physical versions charges distinct high read events,
    regardless of how its versions were created. -/
theorem peak_live_reads (p : Program) (pre post : List Inst) (S : Nat)
    {m f : Mem} {c cf : Nat} (he : p.ops = pre ++ post)
    (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1) :
    (liveTau post p.outputs).length - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  have hc := suffix_exit_reads_ge S p post hr hout
  unfold opsReadsAbove
  rw [he, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  omega

/-- A projected zero cannot occupy one of the ports at a saturated cut. -/
theorem zero_port_strict (gs ws : List (Nat → Bool))
    (hpiv : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hspan : ∀ v ∈ ws, InSpan portSpace gs v)
    (hz : portSpace.zero ∈ gs) : ws.length < gs.length := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hz
  have hmono : ∀ v ∈ before ++ portSpace.zero :: after,
      InSpan portSpace (before ++ after) v := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact inSpan_mem portSpace _ (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact inSpan_zero portSpace _
      · exact inSpan_mem portSpace _ (List.mem_append_right _ h)
  have hlen := pivots_le_length portSpace (before ++ after) ws (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) hpiv
    (fun v hv => inSpan_mono portSpace _ hmono (hspan v hv))
  simp only [List.length_append, List.length_cons] at hlen ⊢
  omega

/-- If 35 pivots can be routed through a cut and at most ten expensive reads
    remain, all 35 cut ports have nonzero projected values. -/
theorem saturated_cut_no_zero (p : Program) (post : List Inst)
    (project : Poly → Nat → Bool) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hbudget : countGt 25 (allSrcs post) + exitReadsAbove 25 p ≤ 10)
    (ws : List (Nat → Bool)) (hlen : ws.length = 35)
    (hpiv : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hspan : ∀ v ∈ ws, InSpan portSpace (liveValues project m post p.outputs) v) :
    portSpace.zero ∉ liveValues project m post p.outputs := by
  intro hz
  have hwidth := zero_port_strict _ ws hpiv hspan hz
  have hc := suffix_exit_reads_ge 25 p post hr hout
  simp only [liveValues, List.length_map, hlen] at hwidth
  omega

/-- Between the two rank losses, a zero-projected product has no later
    consumer when the cut already needs all 35 ports. -/
theorem saturated_mul_destination_dead (p : Program) (i : Inst) (post : List Inst)
    (project : Poly → Nat → Bool) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hbudget : countGt 25 (allSrcs post) + exitReadsAbove 25 p ≤ 10)
    (ws : List (Nat → Bool)) (hlen : ws.length = 35)
    (hpiv : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hspan : ∀ v ∈ ws, InSpan portSpace (liveValues project m post p.outputs) v)
    (hz : project ((memGet m (instDst i)).getD []) = portSpace.zero) :
    instDst i ∉ liveTau post p.outputs := by
  intro hl
  exact saturated_cut_no_zero p post project hr hout hbudget ws hlen hpiv hspan
    (List.mem_map.mpr ⟨instDst i, hl, hz⟩)

/-- Distinct read-before-write versions are used even across a copy or recomputation.
    If every live multiplication along a window maps to zero (or is unread), its
    whole projected useful span is contained in that of the starting cut. -/
theorem window_live_span (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (win tail : List Inst) (outs : List Nat) {m last : Mem} {c cl : Nat}
    (hr : runOps m c win = some (last,cl))
    (hm : ∀ pre i rest before next cb cn, win = pre ++ i :: rest →
      runOps m c pre = some (before,cb) → stepInst before cb i = some (next,cn) →
      isMulInst i = true → instDst i ∈ liveTau (rest ++ tail) outs →
      project ((memGet next (instDst i)).getD []) = portSpace.zero) :
    ∀ w ∈ liveValues project last tail outs,
      InSpan portSpace (liveValues project m (win ++ tail) outs) w := by
  induction win generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact fun _ h => inSpan_mem portSpace _ h
  | cons i win ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [hs] at hr
      have hi := step_live_span project hz hadd hsub (win ++ tail) outs hs []
        (fun hh hl => by
          rw [hm [] i win m next c cn rfl rfl hs hh hl]
          exact inSpan_zero portSpace [])
      intro w hw
      apply inSpan_mono portSpace (liveValues project next (win ++ tail) outs)
      · intro v hv
        simpa using hi v hv
      · exact ih hr (by
          intro pre j rest before next₁ cb cn₁ he hp hst hmul hl
          exact hm (i :: pre) j rest before next₁ cb cn₁ (by simp [he])
            (by simpa only [runOps, hs] using hp) hst hmul hl) w hw

/-- A wedge has dependent contractions whenever the cross-evaluation vanishes.
    These are the two rows of the same two-by-two coefficient matrix. -/
theorem wedge_rows_dependent (a b c d : Bool) (x y : LinVec)
    (hz : bxor (a && d) (b && c) = false)
    (hx : vAdd (vScale a y) (vScale b x) ≠ vZero) :
    vAdd (vScale c y) (vScale d x) = vZero ∨
      vAdd (vScale c y) (vScale d x) = vAdd (vScale a y) (vScale b x) := by
  have h00 : vAdd (vScale false y) (vScale false x) = vZero := by
    funext i
    rfl
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bxor]

def outer {α β : Type} (r : α → Bool) (s : β → Bool) : α → β → Bool :=
  fun i j => r i && s j

private theorem outer_second_inj {α β : Type} {r r' : α → Bool} {s s' : β → Bool}
    {i : α} {j : β} (hi : r i = true) (hj : s j = true)
    (he : outer r s = outer r' s') : s = s' := by
  have h := congrFun (congrFun he i) j
  simp only [outer, hi, hj, Bool.and_self] at h
  have hi' : r' i = true := (Bool.and_eq_true_iff.mp h.symm).1
  funext k
  simpa only [outer, hi, hi', Bool.true_and] using congrFun (congrFun he i) k

/-- In a two-functional output image plus one seed with zero first contraction,
    any two wedge signatures with nonzero first contraction share that first
    contraction. The hypotheses encode dependent rows for the wedge signatures. -/
theorem one_seed_signature {α β : Type} (v w : α → Bool) (a : α → β → Bool)
    (hw : ∃ i, w i = true)
    (hvw : ∃ i, bxor (v i) (w i) = true)
    (b b' : β → Bool)
    (hb : ∃ j, b j = true)
    (h : a = outer w b ∨ a = outer (fun i => bxor (v i) (w i)) b)
    (h' : a = outer w b' ∨ a = outer (fun i => bxor (v i) (w i)) b') :
    outer v b = outer v b' := by
  obtain ⟨iw, hiw⟩ := hw
  obtain ⟨ix, hix⟩ := hvw
  obtain ⟨j, hj⟩ := hb
  have he : b = b' := by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact outer_second_inj hiw hj (h.symm.trans h')
    · exact outer_second_inj hiw hj (h.symm.trans h')
    · exact outer_second_inj (r := fun i => bxor (v i) (w i)) hix hj (h.symm.trans h')
    · exact outer_second_inj (r := fun i => bxor (v i) (w i)) hix hj (h.symm.trans h')
  rw [he]

/-- Solving for the extra seed in a dependent pair of contractions. -/
theorem seed_residue {α β : Type} (v w : α → Bool) (a : α → β → Bool)
    (b : β → Bool) (e : Bool)
    (hw : ∃ i, w i = true)
    (hvw : ∃ i, bxor (v i) (w i) = true)
    (hb : ∃ j, b j = true)
    (h : (fun i j => bxor (outer w b i j) (e && a i j)) = (fun _ _ => false) ∨
      (fun i j => bxor (outer w b i j) (e && a i j)) = outer v b) :
    a = outer w b ∨ a = outer (fun i => bxor (v i) (w i)) b := by
  obtain ⟨j, hj⟩ := hb
  rcases h with h | h <;> cases e
  · obtain ⟨i, hi⟩ := hw
    have hh := congrFun (congrFun h i) j
    simp [outer, hi, hj, bxor] at hh
  · left
    funext i k
    have hh := congrFun (congrFun h i) k
    simp only [Bool.true_and] at hh
    cases hwi : w i <;> cases hbk : b k <;> cases ha : a i k <;>
      simp_all [outer, bxor]
  · obtain ⟨i, hi⟩ := hvw
    have hh := congrFun (congrFun h i) j
    cases hv : v i <;> cases hwi : w i <;> simp_all [outer, bxor]
  · right
    funext i k
    have hh := congrFun (congrFun h i) k
    simp only [Bool.true_and] at hh
    cases hvi : v i <;> cases hwi : w i <;> cases hbk : b k <;>
      cases ha : a i k <;> simp_all [outer, bxor]

end Matmul4x4.Proofs.SuccessiveRankCuts
