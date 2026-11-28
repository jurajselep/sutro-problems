import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.HeadEviction

open Spec Pigeonhole SpaceTime TierDecomp CutwidthM1 DependencyPaths

/- Saturation and evicted-vector elimination are adapted from attempt 425. -/
private theorem encodeBits_lt {V : Type} (ev : Nat → V → Bool) (n : Nat) (x : V) :
    encodeBits ev n x < pow2 n := by
  induction n generalizing ev with
  | zero => simp [encodeBits, pow2_zero]
  | succ n ih =>
    have h := ih (fun i => ev (i+1))
    rw [encodeBits, pow2_succ]
    split <;> omega

private theorem injective_of_surj {n : Nat} {f : Nat → Nat}
    (hs : ∀ y, y < n → ∃ x, x < n ∧ f x = y) :
    ∀ i j, i < n → j < n → f i = f j → i = j := by
  intro i j hi hj he
  by_cases hEq : i = j
  · exact hEq
  have hn := hEq
  let g := fun x => f (if x < j then x else x+1)
  have hp := surj_le (n-1) n g (by
    intro y hy
    obtain ⟨x,hx,heq⟩ := hs y hy
    have h : ∃ x, x < n ∧ x ≠ j ∧ f x = y := by
      by_cases hxj : x = j
      · subst x
        exact ⟨i,hi,hn,he.trans heq⟩
      · exact ⟨x,hx,hxj,heq⟩
    obtain ⟨x,hx,hxj,heq⟩ := h
    by_cases hlt : x < j
    · exact ⟨x, by omega, by simp [g, hlt, heq]⟩
    · refine ⟨x-1, by omega, ?_⟩
      have hge : ¬ x-1 < j := by omega
      have hx' : x-1+1 = x := by omega
      simp [g, hge, hx', heq])
  omega

/-- At capacity, witnesses with independent observations span the entire
    cut space. The observations may discard arbitrary coordinates. -/
private theorem tight_cut_span {V : Type} (M : XorMod V) (gs ws : List V)
    (ev : Nat → V → Bool)
    (hz : ∀ j, ev j M.zero = false)
    (ha : ∀ j x y, ev j (M.add x y) = bxor (ev j x) (ev j y))
    (hp : ∀ i j, i < ws.length → j < ws.length → ev j (nthDef M.zero ws i) = (i == j))
    (hn : gs.length ≤ ws.length) (hs : ∀ w ∈ ws, InSpan M gs w)
    {x : V} (hx : InSpan M gs x) : InSpan M ws x := by
  have hlen := Nat.le_antisymm hn (pivots_le_length M gs ws ev hz ha hp hs)
  let f := fun m => encodeBits ev ws.length (comb M gs m)
  have hcover : ∀ y, y < pow2 ws.length → ∃ m, m < pow2 gs.length ∧ f m = y := by
    intro y hy
    obtain ⟨m,hm,he⟩ :=
      inSpan_mono M ws hs (show InSpan M ws (comb M ws y) from ⟨y,hy,rfl⟩)
    exact ⟨m,hm,by simp only [f,he,encodeBits_comb_pivots M ws ev hz ha hp y hy]⟩
  obtain ⟨b,hb,rfl⟩ := hx
  let y := f b
  have hy : y < pow2 ws.length := encodeBits_lt _ _ _
  obtain ⟨m,hm,he⟩ :=
    inSpan_mono M ws hs (show InSpan M ws (comb M ws y) from ⟨y,hy,rfl⟩)
  have hfm : f m = f b := by
    change encodeBits ev ws.length (comb M gs m) = y
    rw [he, encodeBits_comb_pivots M ws ev hz ha hp y hy]
  have hi := injective_of_surj (n := pow2 gs.length) (f := f)
    (by simpa only [hlen] using hcover) m b hm hb hfm
  exact ⟨y,hy,by simpa only [hi] using he.symm⟩

noncomputable def cutValues (project : Poly → Nat → Bool) (m : Mem)
    (ops : List Inst) (outs : List Nat) : List (Nat → Bool) :=
  (liveTau ops outs).map (fun a => project ((memGet m a).getD []))

private theorem span_cons_split (seed x : Nat → Bool) (gs : List (Nat → Bool))
    (hx : InSpan portSpace (seed :: gs) x) :
    InSpan portSpace gs x ∨ InSpan portSpace gs (portSpace.add seed x) := by
  obtain ⟨mask, hm, he⟩ := hx
  simp only [List.length_cons, pow2_succ] at hm
  have hrest : InSpan portSpace gs (comb portSpace gs (mask / 2)) :=
    ⟨mask / 2, by omega, rfl⟩
  simp only [comb] at he
  split at he
  · right
    rw [← he, ← portSpace.add_assoc, portSpace.add_self, portSpace.zero_add]
    exact hrest
  · exact Or.inl (he ▸ hrest)

/-- At a width-tight head, an observation that sees the sole evicted version
    and annihilates the surviving span ensures that every old combination
    annihilated by that observation survives the head. -/
private theorem producer_survives_head_eviction (project : Poly → Nat → Bool)
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (gone : Nat) (evicted : Poly) (he : memGet m gone = some evicted)
    (survives : ∀ a ∈ liveTau (i :: tail) outs, a ≠ gone →
      a ∈ liveTau tail outs ∧ a ≠ instDst i)
    (observe : (Nat → Bool) → Bool) (hz : observe portSpace.zero = false)
    (ha : ∀ x y, observe (portSpace.add x y) = bxor (observe x) (observe y))
    (hseen : observe (project evicted) = true)
    (hhidden : ∀ v ∈ cutValues project next tail outs, observe v = false)
    {v : Nat → Bool} (hv : InSpan portSpace (cutValues project m (i :: tail) outs) v)
    (hpure : observe v = false) :
    InSpan portSpace (cutValues project next tail outs) v := by
  let after := cutValues project next tail outs
  have transfer : InSpan portSpace (project evicted :: after) v :=
    inSpan_mono portSpace (cutValues project m (i :: tail) outs) (by
      intro x hx
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hx
      by_cases h : a = gone
      · subst a
        exact inSpan_mem portSpace _ (by simp [he])
      · obtain ⟨hl, hd⟩ := survives a ha' h
        exact inSpan_mem portSpace _ (List.Mem.tail _ (List.mem_map.mpr
          ⟨a, hl, by rw [stepInst_other_eq hs hd]⟩))) hv
  rcases span_cons_split (project evicted) v after transfer with h | h
  · exact h
  · obtain ⟨mask, _, hm⟩ := h
    have heval := eval_comb_false_of_all_false portSpace after observe hz ha hhidden mask
    rw [hm, ha, hseen, hpure] at heval
    contradiction


private theorem stable_of_equal_width {i : Inst} {tail : List Inst} {outs : List Nat}
    (hwidth : (liveTau (i :: tail) outs).length ≤ (liveTau tail outs).length)
    {gone : Nat} (hgone : gone ∈ liveTau (i :: tail) outs)
    (hlab : ¬ (gone ∈ liveTau tail outs ∧ gone ≠ instDst i)) :
    ∀ a ∈ liveTau (i :: tail) outs, a ≠ gone →
      a ∈ liveTau tail outs ∧ a ≠ instDst i := by
  classical
  intro a ha hne
  apply Classical.byContradiction
  intro hn
  let stable := (liveTau tail outs).filter (fun x => decide (x ≠ instDst i))
  have hstable : ∀ x ∈ stable, x ∈ liveTau (i :: tail) outs := by
    intro x hx
    have hh := List.mem_filter.mp hx
    exact (mem_dedupNat _).mpr (mem_liveAt_of_ne_dst _ _
      ((mem_dedupNat _).mp hh.1) (of_decide_eq_true hh.2))
  have hfilter (x : Nat) : x ∈ stable ↔ x ∈ liveTau tail outs ∧ x ≠ instDst i := by
    simp [stable]
  have hndBase := noDup_dedupNat (liveAt tail outs)
  have hnd : NoDup stable := noDup_filter _ hndBase
  have hnd₂ : NoDup (gone :: a :: stable) :=
    ⟨by simp [hfilter, hne.symm, hlab], ⟨fun h => hn ((hfilter _).mp h), hnd⟩⟩
  have hbound := noDup_sublist_le 0 hnd₂ (ys := liveTau (i :: tail) outs) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hgone
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hstable x hx)
  have hle := noDup_sublist_le 0 hndBase (ys := instDst i :: stable) (by
    intro x hx
    by_cases he : x = instDst i
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr ((hfilter x).mpr ⟨hx, he⟩)))
  simp only [List.length_cons] at hbound hle
  change (liveTau tail outs).length ≤ stable.length + 1 at hle
  omega

/-- A saturated successor cut whose independent demands all ignore an
    observation must lose the unique old version seen by that observation.
    Every old combination ignored by the observation passes through the head. -/
theorem saturated_head_transport (project : Poly → Nat → Bool)
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (observe : (Nat → Bool) → Bool) (hz : observe portSpace.zero = false)
    (ha : ∀ x y, observe (portSpace.add x y) = bxor (observe x) (observe y))
    (ws : List (Nat → Bool)) (ev : Nat → (Nat → Bool) → Bool)
    (ez : ∀ j, ev j portSpace.zero = false)
    (ea : ∀ j x y, ev j (portSpace.add x y) = bxor (ev j x) (ev j y))
    (pivots : ∀ j k, j < ws.length → k < ws.length →
      ev k (nthDef portSpace.zero ws j) = (j == k))
    (hbefore : (liveTau (i :: tail) outs).length ≤ ws.length)
    (hafter : (liveTau tail outs).length ≤ ws.length)
    (hspan : ∀ w ∈ ws, InSpan portSpace (cutValues project next tail outs) w)
    (hignored : ∀ w ∈ ws, observe w = false)
    (gone : Nat) (evicted : Poly) (hsrc : gone ∈ instSrcs i)
    (he : memGet m gone = some evicted) (hseen : observe (project evicted) = true) :
    (¬ (gone ∈ liveTau tail outs ∧ gone ≠ instDst i)) ∧
    (∀ a ∈ liveTau (i :: tail) outs, a ≠ gone →
      a ∈ liveTau tail outs ∧ a ≠ instDst i) ∧
    (∀ v, InSpan portSpace (cutValues project m (i :: tail) outs) v →
      observe v = false → InSpan portSpace (cutValues project next tail outs) v) := by
  let gs := cutValues project next tail outs
  have dim := pivots_le_length portSpace gs ws ev ez ea pivots hspan
  have hlen : gs.length = (liveTau tail outs).length := List.length_map _
  have hidden : ∀ v ∈ gs, observe v = false := by
    intro v hv
    obtain ⟨mask,_,hm⟩ := tight_cut_span portSpace gs ws ev ez ea pivots
      (by omega) hspan (inSpan_mem portSpace gs hv)
    rw [← hm]
    exact eval_comb_false_of_all_false portSpace ws observe hz ha hignored mask
  have hgone : gone ∈ liveTau (i :: tail) outs :=
    (mem_dedupNat _).mpr (mem_liveAt_of_src tail outs hsrc)
  have evictedGone : ¬ (gone ∈ liveTau tail outs ∧ gone ≠ instDst i) := by
    intro ⟨hl, hn⟩
    have hm := stepInst_other_eq hs hn
    have hmem : project evicted ∈ gs := List.mem_map.mpr ⟨gone, hl, by rw [hm, he]; rfl⟩
    rw [hidden _ hmem] at hseen
    contradiction
  have stable := stable_of_equal_width (by omega) hgone evictedGone
  exact ⟨evictedGone, stable, fun _ hv hi =>
    producer_survives_head_eviction project i tail outs hs gone evicted he stable
      observe hz ha hseen hidden hv hi⟩

open Algebra RankLossPivots SuffixTrace

def linearPart (p : Nat → Bool) : LinVec := fun j => p j.val

/-- The actual last full pure-read head supplies a source exposing the lost
    linear observation. This uses a physical operand in the original trace. -/
theorem head_source_sees_separator (i : Inst) (tail : List Inst)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hfull : ∀ j, InSpan linXorMod (pureReads m (i :: tail)) (unitVec j))
    (hk : ∀ v ∈ pureReads next tail, dual v = false)
    (j : Fin 32) (hunit : dual (unitVec j) = true) :
    ∃ a v, a ∈ instSrcs i ∧ memGet m a = some v ∧
      qOfPoly v = qZero ∧ dual (lOfPoly v) = true := by
  classical
  apply Classical.byContradiction
  intro hn
  have hk' : ∀ v ∈ pureReads m (i :: tail), dual v = false := by
    intro v hv
    rw [pureReads_cons hs] at hv
    rcases List.mem_append.mp hv with hh | ht
    · obtain ⟨a, x, hsrc, hm, hq, rfl⟩ := stepPure_iff.mp hh
      cases he : dual (lOfPoly x)
      · rfl
      · exact False.elim (hn ⟨a, x, hsrc, hm, hq, he⟩)
    · exact hk _ ht
  obtain ⟨mask,_,hm⟩ := hfull j
  rw [← hm] at hunit
  rw [eval_comb_false_of_all_false linXorMod _ dual hz ha hk' mask] at hunit
  contradiction


private theorem width_le_budget (p : Program) (pre post : List Inst)
    (hops : p.ops = pre ++ post) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    (liveTau post p.outputs).length ≤ 35 := by
  have h := suffix_exit_reads_ge 25 p post hr hout
  unfold opsReadsAbove at budget
  rw [hops, sumList_append, sumList_ops_eq_countGt_allSrcs,
    sumList_ops_eq_countGt_allSrcs] at budget
  omega

/-- At the actual full-pure-read boundary, a rank-35 successor witness
    identifies the sole evicted old version and carries all combinations
    with zero observed linear part. The projection can retain every
    quadratic coordinate or any collection of contractions. -/
theorem transport_at_rank_loss (p : Program) (pre tail : List Inst) (i : Inst)
    (hops : p.ops = pre ++ i :: tail)
    {m next f : Mem} {c nc cf : Nat} (hs : stepInst m c i = some (next,nc))
    (ht : runOps next nc tail = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10)
    (hfull : ∀ j, InSpan linXorMod (pureReads m (i :: tail)) (unitVec j))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hk : ∀ v ∈ pureReads next tail, dual v = false)
    (j : Fin 32) (hunit : dual (unitVec j) = true)
    (project : Poly → Nat → Bool)
    (coherent : ∀ v, linearPart (project v) = lOfPoly v)
    (ws : List (Nat → Bool)) (hw : ws.length = 35)
    (ev : Nat → (Nat → Bool) → Bool)
    (ez : ∀ j, ev j portSpace.zero = false)
    (ea : ∀ j x y, ev j (portSpace.add x y) = bxor (ev j x) (ev j y))
    (pivots : ∀ j k, j < ws.length → k < ws.length →
      ev k (nthDef portSpace.zero ws j) = (j == k))
    (hspan : ∀ w ∈ ws, InSpan portSpace (cutValues project next tail p.outputs) w)
    (hignored : ∀ w ∈ ws, dual (linearPart w) = false) :
    ∃ gone evicted, gone ∈ instSrcs i ∧ memGet m gone = some evicted ∧
      qOfPoly evicted = qZero ∧ dual (lOfPoly evicted) = true ∧
      ¬ (gone ∈ liveTau tail p.outputs ∧ gone ≠ instDst i) ∧
      (∀ a ∈ liveTau (i :: tail) p.outputs, a ≠ gone →
        a ∈ liveTau tail p.outputs ∧ a ≠ instDst i) ∧
      (∀ v, InSpan portSpace (cutValues project m (i :: tail) p.outputs) v →
        dual (linearPart v) = false →
        InSpan portSpace (cutValues project next tail p.outputs) v) := by
  obtain ⟨gone, evicted, hsrc, he, hq, hseen⟩ :=
    head_source_sees_separator i tail hs dual hz ha hfull hk j hunit
  have hr : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps, hs] using ht
  have hb := width_le_budget p pre (i :: tail) hops hr hout budget
  have hop' : p.ops = (pre ++ [i]) ++ tail := by
    simpa only [List.append_assoc, List.singleton_append] using hops
  have hf := width_le_budget p (pre ++ [i]) tail hop' ht hout budget
  refine ⟨gone, evicted, hsrc, he, hq, hseen, ?_⟩
  exact saturated_head_transport project i tail p.outputs hs (fun v => dual (linearPart v))
    hz (fun x y => ha (linearPart x) (linearPart y)) ws ev ez ea pivots (by simpa only [hw] using hb) (by simpa only [hw] using hf)
    hspan hignored gone evicted hsrc he (by simpa only [coherent] using hseen)

private theorem observed_zero {V : Type} (ev : Nat → V → Bool)
    (n : Nat) (x : V) (hx : ∀ j, j < n → ev j x = false) :
    encodeBits ev n x = 0 := by
  induction n generalizing ev with
  | zero => rfl
  | succ n ih =>
    simp only [encodeBits, hx 0 (by omega), Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [ih _ (fun j hj => hx (j+1) (by omega)), Nat.mul_zero]

/-- At a saturated cut, an unseen vector in the full span must vanish.
    The observations can use only the first of two quadratic contractions. -/
theorem invisible_at_tight_cut {V : Type} (M : XorMod V) (gs ws : List V)
    (ev : Nat → V → Bool)
    (hz : ∀ j, ev j M.zero = false)
    (ha : ∀ j x y, ev j (M.add x y) = bxor (ev j x) (ev j y))
    (hp : ∀ i j, i < ws.length → j < ws.length → ev j (nthDef M.zero ws i) = (i == j))
    (hn : gs.length ≤ ws.length) (hs : ∀ w ∈ ws, InSpan M gs w)
    {x : V} (hx : InSpan M gs x) (hzero : ∀ j, j < ws.length → ev j x = false) :
    x = M.zero := by
  obtain ⟨mask,hm,rfl⟩ := tight_cut_span M gs ws ev hz ha hp hn hs hx
  have h := encodeBits_comb_pivots M ws ev hz ha hp mask hm
  rw [observed_zero ev _ _ hzero] at h
  rw [← h, comb_zero]


private theorem comb_shadow (shadow : (Nat → Bool) → (Nat → Bool))
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (gs : List (Nat → Bool)) (mask : Nat) :
    comb portSpace (gs.map shadow) mask = shadow (comb portSpace gs mask) := by
  induction gs generalizing mask with
  | nil => exact h0.symm
  | cons g gs ih =>
    simp only [List.map_cons, comb]
    split <;> simp only [ih, ha]

private theorem lift_witnesses (shadow : (Nat → Bool) → (Nat → Bool))
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (gs ws : List (Nat → Bool))
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (hs : ∀ w ∈ ws, InSpan portSpace (gs.map shadow) w) :
    ∃ lifts : List (Nat → Bool), lifts.length = ws.length ∧
      (∀ w ∈ lifts, InSpan portSpace gs w) ∧
      (∀ i j, i < lifts.length → j < lifts.length →
        shadow (nthDef portSpace.zero lifts i) j = (i == j)) := by
  classical
  have hex (w) (hw : w ∈ ws) : ∃ v, InSpan portSpace gs v ∧ shadow v = w := by
    obtain ⟨mask, hm, he⟩ := hs w hw
    exact ⟨comb portSpace gs mask, ⟨mask, by simpa using hm, rfl⟩,
      (comb_shadow shadow h0 ha gs mask).symm.trans he⟩
  let g (w : Nat → Bool) := if hw : w ∈ ws then (hex w hw).choose else portSpace.zero
  have hg (w) (hw : w ∈ ws) : InSpan portSpace gs (g w) ∧ shadow (g w) = w := by
    simpa only [g, dite_eq_left hw] using (hex w hw).choose_spec
  refine ⟨ws.map g, by simp, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact (hg w hw).1
  · intro i j hi hj
    have hi' : i < ws.length := by simpa using hi
    have nthMap (xs : List (Nat → Bool)) (k : Nat) (hk : k < xs.length) :
        nthDef portSpace.zero (xs.map g) k = g (nthDef portSpace.zero xs k) := by
      induction xs generalizing k with
      | nil => simp at hk
      | cons w xs ih =>
        cases k with
        | zero => rfl
        | succ k =>
          simp only [List.map_cons, nthDef_succ]
          exact ih k (by simpa using hk)
    have nth := nthMap ws i hi'
    rw [nth, (hg _ (nthDef_mem _ _ _ hi')).2]
    exact hp i j hi' (by simpa using hj)



private theorem subspan_after_head (project : Poly → Nat → Bool)
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc)) :
    cutValues project next tail outs ⊆
      project ((memGet next (instDst i)).getD []) :: cutValues project m (i :: tail) outs := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  by_cases he : a = instDst i
  · subst a
    exact List.Mem.head _
  · apply List.Mem.tail
    exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr
      (mem_liveAt_of_ne_dst _ _ ((mem_dedupNat _).mp ha) he),
      by rw [stepInst_other_eq hs he]⟩

/-- The head and the incoming cut form a tight pool. An independent
    observation of the whole pool lets any projected successor representation
    lift to the same full producer value. The successor may evict two sources. -/
theorem lift_head_transport (project : Poly → Nat → Bool)
    (shadow : (Nat → Bool) → Nat → Bool)
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (ws : List (Nat → Bool))
    (pivots : ∀ j k, j < ws.length → k < ws.length →
      nthDef portSpace.zero ws j k = (j == k))
    (hwidth : (liveTau (i :: tail) outs).length < ws.length)
    (hspan : ∀ w ∈ ws, InSpan portSpace
      ((project ((memGet next (instDst i)).getD []) ::
        cutValues project m (i :: tail) outs).map shadow) w)
    (v : Nat → Bool)
    (hv : InSpan portSpace (cutValues project m (i :: tail) outs) v)
    (hshadow : InSpan portSpace ((cutValues project next tail outs).map shadow) (shadow v)) :
    InSpan portSpace (cutValues project next tail outs) v := by
  let gs := project ((memGet next (instDst i)).getD []) :: cutValues project m (i :: tail) outs
  let after := cutValues project next tail outs
  obtain ⟨lifts, hl, hls, hp⟩ := lift_witnesses shadow h0 ha gs ws pivots hspan
  obtain ⟨mask, hm, he⟩ := hshadow
  let w := comb portSpace after mask
  have hw : InSpan portSpace after w := ⟨mask, by simpa only [List.length_map] using hm, rfl⟩
  have eq : shadow w = shadow v := (comb_shadow shadow h0 ha after mask).symm.trans he
  have vg := inSpan_mono portSpace (cutValues project m (i :: tail) outs)
    (fun _ hx => inSpan_mem portSpace gs (List.Mem.tail _ hx)) hv
  have wg := inSpan_mono portSpace after
    (fun _ hx => inSpan_mem portSpace gs (subspan_after_head project i tail outs hs hx)) hw
  have zero : portSpace.add v w = portSpace.zero := by
    refine invisible_at_tight_cut portSpace gs lifts (fun k x => shadow x k)
      (fun k => congrFun h0 k) (fun k x y => congrFun (ha x y) k)
      hp ?_ hls (inSpan_add portSpace gs vg wg) ?_
    · simp only [hl, gs, List.length_cons, cutValues, List.length_map]
      omega
    · intro k _
      rw [ha, eq]
      exact bxor_self _
  have h : v = w := by
    have h' := congrArg (fun x => portSpace.add x w) zero
    rwa [portSpace.add_assoc, portSpace.add_self, portSpace.add_zero, portSpace.zero_add] at h'
  exact h ▸ hw


open FourUse LoomisWhitney

private def portUnit (i : Fin 36) : Nat → Bool := fun j => i.val == j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero :
    ∀ (i j : Fin 4) (x : Fin 32), lOfPoly (nthDef [] (expectedMatmulOutputs 4)
      (4*i.val+j.val)) x = false := by decide

private theorem upper_unit (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (i : Fin 36) (hi : 32 ≤ i.val) (t : Fin 4) (ht : t.val = i.val - 32) :
    rankLossProjection dual coord (nthDef [] (expectedMatmulOutputs 4)
      (4*(row t).val + (col t).val)) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp [rankLossProjection, portUnit, hj, expected_linear_zero, show i.val ≠ j by omega]
  · by_cases hk : j - 32 < 4
    · simp only [rankLossProjection, hj, dite_false, hk, dite_true, qOfPoly_expected, hp, portUnit]
      change (t.val == j - 32) = (i.val == j)
      by_cases hij : i.val = j
      · simp [ht, hij]
      · have hdiff : t.val ≠ j-32 := by omega
        rw [beq_false_of_ne' hdiff, beq_false_of_ne' hij]
    · simp [rankLossProjection, portUnit, hj, hk, show i.val ≠ j by omega]

private theorem dual_scaled_zero (dual : LinVec → Bool) (hz : dual vZero = false)
    {x : LinVec} (hx : dual x = false) (b : Bool) : dual (vScale b x) = false := by
  cases b
  · exact hz
  · have he : vScale true x = x := by funext i; simp [vScale]
    exact he ▸ hx

private theorem product_projects_zero (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    {m next : Mem} {c nextCost d s t : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c (.mul d s t) = some (next,nextCost))
    (hk : ∀ a v, a ∈ instSrcs (.mul d s t) → memGet m a = some v →
      qOfPoly v = qZero → dual (lOfPoly v) = false)
    {v : Poly} (hv : memGet next d = some v) :
    rankLossProjection dual coord v = portSpace.zero := by
  obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
  simp only [memGet_memSet_eq,Option.some.injEq] at hv
  subst v
  obtain ⟨_,hl,hq,hclean⟩ := polyMulChecked_props (hd s x hx) (hd t y hy) hprod
  have hzero : ∀ k, dual (iota (qOfPoly z) k) = false := by
    intro k
    by_cases hqz : qOfPoly z = qZero
    · rw [hqz]; exact hz
    · obtain ⟨hx₀,hy₀⟩ := hclean hqz
      have hu := hk s x (by simp [instSrcs]) hx hx₀
      have hw := hk t y (by simp [instSrcs]) hy hy₀
      rw [hq,iota_wedge,ha,dual_scaled_zero dual hz hw,dual_scaled_zero dual hz hu]
      rfl
  funext j
  change rankLossProjection dual coord z j = false
  by_cases hj : j < 32
  · simp [rankLossProjection, hj, hl, vZero]
  · simp [rankLossProjection, hj, hzero]

private theorem pure_read_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (coord : Fin 4 → Fin 32) {m f : Mem} {c cf : Nat} {post : List Inst}
    (hr : runOps m c post = some (f,cf)) (gs : List (Nat → Bool))
    (hreads : ∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v)) :
    ∀ u ∈ pureReads m post, InSpan portSpace gs (linearPorts u) := by
  intro u hu
  obtain ⟨pre,i,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,rfl⟩ := reads_source hr hu
  have h := hreads pre i rest m₁ c₁ a v he hp ha hv
  have eq : rankLossProjection dual coord v = linearPorts (lOfPoly v) := by
    funext j
    by_cases hj : j < 32
    · simp [hj, rankLossProjection, linearPorts]
    · simp only [rankLossProjection, linearPorts, dite_eq_right hj, hq]
      split
      · exact hz
      · rfl
  rwa [eq] at h


private theorem projected_replay (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (post : List Inst) (outs : List Nat) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (seeds : List (Nat → Bool))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂) :
    let gs := seeds ++ cutValues project m post outs
    (∀ a ∈ outs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) ∧
    (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (project v)) := by
  apply replay_ports project hadd hsub seeds _ (fun _ h => List.mem_append_left _ h)
    post outs hr hgate
  intro a ha v hv
  exact inSpan_mem portSpace _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨a, (mem_dedupNat _).mpr ha, by simp [hv]⟩))

private theorem suffix_zero_gate (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (tail : List Inst) {start : Mem} {cost : Nat}
    (hd : ∀ a v, memGet start a = some v → ValidDeg v)
    (hk : ∀ x ∈ pureReads start tail, dual x = false) :
    ∀ pre i rest m₁ m₂ c₁ c₂, tail = pre ++ i :: rest →
      runOps start cost pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts (rankLossProjection dual coord) [] i m₁ m₂ := by
  intro pre i rest m₁ m₂ c₁ c₂ htail hpre hstep hmul v hv
  cases i with
  | mul d s t =>
    have hvd := runOps_preserves_validDeg pre hpre hd
    have he := product_projects_zero dual coord hz ha hvd hstep
      (fun a w hsrc hw hq => hk _ (htail ▸ read_mem pre rest hpre hstep hsrc hw hq)) hv
    rw [he]
    exact inSpan_zero portSpace _
  | add | sub | copy => contradiction

private theorem bounded_quad_span (gs : List (Nat → Bool)) (v : Nat → Bool)
    (hlo : ∀ j < 32, v j = false) (hhi : ∀ j, 36 ≤ j → v j = false)
    (hport : ∀ j : Fin 4, InSpan portSpace gs (portUnit ⟨32 + j.val, by omega⟩)) :
    InSpan portSpace gs v := by
  let V := fun t : Fin 4 => if v (32 + t.val) then portUnit ⟨32+t.val, by omega⟩
    else portSpace.zero
  have hv (t : Fin 4) : InSpan portSpace gs (V t) := by
    unfold V
    split
    · exact hport t
    · exact inSpan_zero portSpace gs
  have eval (t : Fin 4) (j : Nat) : V t j = (v (32 + t.val) && (32 + t.val == j)) := by
    unfold V
    cases v (32 + t.val) <;> rfl
  have he : portSpace.add (V 0) (portSpace.add (V 1) (portSpace.add (V 2) (V 3))) = v := by
    funext j
    change bxor (V 0 j) (bxor (V 1 j) (bxor (V 2 j) (V 3 j))) = v j
    have e3 : (3 : Fin 4).val = 3 := rfl
    by_cases hlow : j < 32
    · have hd0 : 32 ≠ j := by omega
      have hd1 : 33 ≠ j := by omega
      have hd2 : 34 ≠ j := by omega
      have hd3 : 35 ≠ j := by omega
      rw [hlo j hlow]
      simp [eval, e3, beq_false_of_ne' hd0, beq_false_of_ne' hd1, beq_false_of_ne' hd2, beq_false_of_ne' hd3, bxor_false]
    · by_cases hhigh : 36 ≤ j
      · have hd0 : 32 ≠ j := by omega
        have hd1 : 33 ≠ j := by omega
        have hd2 : 34 ≠ j := by omega
        have hd3 : 35 ≠ j := by omega
        rw [hhi j hhigh]
        simp [eval, e3, beq_false_of_ne' hd0, beq_false_of_ne' hd1, beq_false_of_ne' hd2, beq_false_of_ne' hd3, bxor_false]
      · have hj : j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
        rcases hj with rfl | rfl | rfl | rfl <;>
          simp [eval, e3, bxor_false, false_bxor]
  rw [← he]
  exact inSpan_add portSpace gs (hv 0)
    (inSpan_add portSpace gs (hv 1) (inSpan_add portSpace gs (hv 2) (hv 3)))


/-- The four contracted output pivots in the suffix already span the entire
    quadratic part of the first observation. At width 35, the head seed
    plus the incoming values have 36 independent observations, so a
    projected representation of a prefix producer lifts to its full value.
    This step requires neither a rank-31 successor nor a unique eviction. -/
theorem transport_quadratic_through_head (p : Program) (pre tail : List Inst) (i : Inst)
    (hops : p.ops = pre ++ i :: tail)
    {m next f : Mem} {c nc cf : Nat} (hs : stepInst m c i = some (next,nc))
    (ht : runOps next nc tail = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10)
    (hfull : ∀ j, InSpan linXorMod (pureReads m (i :: tail)) (unitVec j))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hk : ∀ v ∈ pureReads next tail, dual v = false)
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (project : Poly → Nat → Bool) (shadow : (Nat → Bool) → Nat → Bool)
    (h0 : shadow portSpace.zero = portSpace.zero)
    (hadd : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (coherent : ∀ v, shadow (project v) = rankLossProjection dual coord v)
    (v : Nat → Bool) (hv : InSpan portSpace (cutValues project m (i :: tail) p.outputs) v)
    (hquad : ∀ j < 32, shadow v j = false) :
    InSpan portSpace (cutValues project next tail p.outputs) v := by
  let proj := rankLossProjection dual coord
  let seed := proj ((memGet next (instDst i)).getD [])
  have hr : runOps m c (i :: tail) = some (f,cf) := by simpa only [runOps, hs] using ht
  have hout := (collectOutputs_props p.outputs hcol).2.1
  have hwidth := width_le_budget p pre (i :: tail) hops hr hout budget
  have forward := RankLossGates.single_seed_gate dual coord hz ha i tail hs hd hk
  have add := rankLossProjection_add dual coord ha
  have sub := rankLossProjection_sub dual coord ha
  obtain ⟨hfinal,hreads⟩ := projected_replay proj add sub (i :: tail) p.outputs hr [seed] forward
  have hbefore := witnesses_span p hcol dual coord row col hp _ hfull _
    (pure_read_ports dual hz coord hr _ hreads) hfinal
  have hafter := (projected_replay proj add sub tail p.outputs ht []
    (suffix_zero_gate dual coord hz ha tail (stepInst_preserves_validDeg hd hs) hk)).1
  have hmap (mem : Mem) (ops : List Inst) :
      (cutValues project mem ops p.outputs).map shadow = cutValues proj mem ops p.outputs := by
    simp [cutValues, List.map_map, Function.comp_def, proj, coherent]
  have hbound (poly : Poly) (j : Nat) (hj : 36 ≤ j) : proj poly j = false := by
    simp [proj, rankLossProjection, show ¬ j < 32 by omega, show ¬ j - 32 < 4 by omega]
  have hhi : ∀ j, 36 ≤ j → shadow v j = false := by
    intro j hj
    obtain ⟨mask, _, he⟩ := hv
    rw [← he, ← comb_shadow shadow h0 hadd, hmap]
    apply eval_comb_false_of_all_false portSpace _ (fun w => w j)
      rfl (fun _ _ => rfl) _ mask
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hbound _ j hj
  refine lift_head_transport project shadow h0 hadd i tail p.outputs hs witnesses
    (fun j k hj hk' => witnesses_pivot j k (by rwa [witnesses_len] at hj)
      (by rwa [witnesses_len] at hk')) (by rw [witnesses_len]; omega) ?_ v hv ?_
  · simpa only [List.map_cons, coherent, hmap, List.singleton_append] using hbefore
  · rw [hmap]
    apply bounded_quad_span _ _ hquad hhi
    intro j
    let idx := 4*(row j).val + (col j).val
    obtain ⟨hlen, _, hvals⟩ := collectOutputs_props p.outputs hcol
    rw [expectedMatmulOutputs4_len] at hlen
    have hidx : idx < p.outputs.length := by
      change 4*(row j).val + (col j).val < p.outputs.length
      omega
    have h := hafter _ (nthDef_mem 0 p.outputs idx hidx) _ (hvals idx hidx)
    simpa only [List.nil_append, proj, idx,
      upper_unit dual coord row col hp ⟨32+j.val, by omega⟩ (by simp) j (by simp)] using h


/-- All linear and alternating quadratic coordinates, retaining both
    orientations of each matrix entry for direct column lookup. -/
def fullPorts (v : Poly) (j : Nat) : Bool :=
  if h : j < 32 then lOfPoly v ⟨j,h⟩
  else qOfPoly v ⟨((j-32)/32)%32, Nat.mod_lt _ (by decide)⟩
    ⟨(j-32)%32, Nat.mod_lt _ (by decide)⟩

def fullPortShadow (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (v : Nat → Bool) (j : Nat) : Bool :=
  if j < 32 then v j
  else if h : j - 32 < 4 then
    dual (fun c => v (32 + 32*(coord ⟨j-32,h⟩).val + c.val))
  else false

theorem fullPortShadow_zero (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) :
    fullPortShadow dual coord portSpace.zero = portSpace.zero := by
  funext j
  unfold fullPortShadow
  split
  · rfl
  · split
    · exact hz
    · rfl

theorem fullPortShadow_add (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Nat → Bool) :
    fullPortShadow dual coord (portSpace.add x y) =
      portSpace.add (fullPortShadow dual coord x) (fullPortShadow dual coord y) := by
  funext j
  change fullPortShadow dual coord (portSpace.add x y) j =
    bxor (fullPortShadow dual coord x j) (fullPortShadow dual coord y j)
  unfold fullPortShadow
  split
  · rfl
  · split
    · apply ha
    · rfl

private theorem fullPorts_quadratic (v : Poly) (r c : Fin 32) :
    fullPorts v (32 + 32*r.val + c.val) = qOfPoly v r c := by
  obtain ⟨r,hr⟩ := r
  obtain ⟨c,hc⟩ := c
  have hi : ¬ 32 + 32*r + c < 32 := by omega
  simp only [fullPorts, dite_eq_right hi]
  have er : ((32 + 32*r + c - 32) / 32) % 32 = r := by omega
  have ec : (32 + 32*r + c - 32) % 32 = c := by omega
  congr 1
  · exact Fin.ext er
  · exact Fin.ext ec

theorem fullPortShadow_coherent (dual : LinVec → Bool) (coord : Fin 4 → Fin 32) (v : Poly) :
    fullPortShadow dual coord (fullPorts v) = rankLossProjection dual coord v := by
  funext j
  by_cases hj : j < 32
  · simp [fullPortShadow, rankLossProjection, fullPorts, hj]
  · by_cases hk : j - 32 < 4
    · simp [fullPortShadow, rankLossProjection, hj, hk, fullPorts_quadratic]
      rfl
    · simp [fullPortShadow, rankLossProjection, hj, hk]

end Matmul4x4.Proofs.HeadEviction
