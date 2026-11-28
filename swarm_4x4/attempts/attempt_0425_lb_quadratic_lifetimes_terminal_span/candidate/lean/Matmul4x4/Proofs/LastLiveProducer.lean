import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.LastLiveProducer

open Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse LoomisWhitney
open CutwidthM1 DependencyPaths

private theorem step_project (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds gs : List (Nat → Bool)) (hseed : seeds ⊆ gs)
    {i : Inst} {m next : Mem} {c c' : Nat}
    (hs : stepInst m c i = some (next,c'))
    (hmul : MulPorts project seeds i m next)
    (hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v → InSpan portSpace gs (project v))
    {v : Poly} (hv : memGet next (instDst i) = some v) : InSpan portSpace gs (project v) := by
  cases i with
  | mul d s t =>
    exact inSpan_mono portSpace seeds (fun _ h => inSpan_mem portSpace gs (hseed h))
      (hmul rfl _ hv)
  | copy d s =>
    obtain ⟨w, hw, hm⟩ := stepInst_copy_inv hs
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hsrc s _ (by simp [instSrcs]) hw
  | add d s t =>
    obtain ⟨x, y, hx, hy, hm⟩ := stepInst_add_inv hs
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [hadd]
    exact inSpan_add portSpace gs (hsrc s _ (by simp [instSrcs]) hx)
      (hsrc t _ (by simp [instSrcs]) hy)
  | sub d s t =>
    obtain ⟨x, y, hx, hy, hm⟩ := stepInst_sub_inv hs
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [hsub]
    exact inSpan_add portSpace gs (hsrc s _ (by simp [instSrcs]) hx)
      (hsrc t _ (by simp [instSrcs]) hy)

/-- Replay only needs seeds for products whose destination version is subsequently
read or used at exit. Each recomputation is checked at its own step. -/
theorem replay_live_ports (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds gs : List (Nat → Bool)) (hseed : seeds ⊆ gs)
    (post : List Inst) (outs : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → instDst i ∈ liveAt rest outs → MulPorts project seeds i m₁ m₂)
    (hstart : ∀ a ∈ liveAt post outs, ∀ v, memGet m a = some v → InSpan portSpace gs (project v)) :
    (∀ a ∈ outs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) ∧
    (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (project v)) := by
  induction post generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    refine ⟨fun a ha => hstart a (mem_liveAt_nil ha), ?_⟩
    intro pre i rest m₁ c₁ a v h
    cases pre <;> simp at h
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hs] at hr
      have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
          InSpan portSpace gs (project v) :=
        fun a v ha => hstart a (mem_liveAt_of_src tail outs ha) v
      obtain ⟨hb, hrds⟩ := ih hr (by
        intro pre j rest m₁ m₂ c₁ c₂ he hrun hstep hlive
        exact hgate (i :: pre) j rest m₁ m₂ c₁ c₂ (by simp [he])
          (by simpa only [runOps, hs] using hrun) hstep hlive) (by
        intro a ha v hv
        by_cases he : a = instDst i
        · subst a
          exact step_project project hadd hsub seeds gs hseed hs
            (hgate [] i tail m next c cn rfl rfl hs ha) hsrc hv
        · exact hstart a (mem_liveAt_of_ne_dst tail outs ha he) v
            (by rwa [stepInst_other_eq hs he] at hv))
      refine ⟨hb, ?_⟩
      intro pre j rest m₁ c₁ a v he hrun ha hv
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, _⟩ := hrun
        exact hsrc a v ha hv
      | cons k pre =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        exact hrds pre j rest m₁ c₁ a v he (by simpa only [runOps, hs] using hrun) ha hv


/- The saturation counting argument and backward span transport are adapted from
   attempt 365, PairedProducerCut. -/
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
theorem tight_cut_span {V : Type} (M : XorMod V) (gs ws : List V)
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

private theorem transition_span (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (hzero : isMulInst i = true → instDst i ∈ liveTau tail outs →
      project ((memGet next (instDst i)).getD []) = portSpace.zero) :
    ∀ v ∈ cutValues project next tail outs,
      InSpan portSpace (cutValues project m (i :: tail) outs) v := by
  let gs := cutValues project m (i :: tail) outs
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  by_cases he : a = instDst i
  · subst a
    cases hmem : memGet next (instDst i) with
    | none => simpa only [hmem, Option.getD, hz] using inSpan_zero portSpace gs
    | some w =>
      obtain ⟨hfinal,_⟩ := replay_live_ports project hadd hsub [] gs (by simp)
        [i] [instDst i] (m := m) (f := next) (c := c) (cf := nc)
        (by simp only [runOps, hs]) (by
          intro front op rest m₁ m₂ c₁ c₂ hop hrun hstep _ hmul x hx
          cases front with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hop
            obtain ⟨rfl,rfl⟩ := hop
            simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl,rfl⟩ := hrun
            rw [hs, Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl,rfl⟩ := hstep
            have h := hzero hmul ha
            rw [hx] at h
            rw [show project x = portSpace.zero from h]
            exact inSpan_zero portSpace _
          | cons q front => simp at hop) (by
          intro s hsl x hx
          have hsrc : s ∈ instSrcs i := by simpa [liveAt, readBeforeWrite] using hsl
          exact inSpan_mem portSpace gs (List.mem_map.mpr
            ⟨s,(mem_dedupNat _).mpr (mem_liveAt_of_src tail outs hsrc),by simp [hx]⟩))
      simpa only [hmem,Option.getD] using hfinal _ (by simp) _ hmem
  · rw [stepInst_other_eq hs he]
    exact inSpan_mem portSpace gs (List.mem_map.mpr
      ⟨a,(mem_dedupNat _).mpr
        (mem_liveAt_of_ne_dst tail outs ((mem_dedupNat _).mp ha) he),rfl⟩)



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

private theorem seed_separated (shadow : (Nat → Bool) → (Nat → Bool))
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (seed : Nat → Bool) (gs ws : List (Nat → Bool))
    (hn : gs.length < ws.length)
    (hp : ∀ i j, i < ws.length → j < ws.length →
      shadow (nthDef portSpace.zero ws i) j = (i == j))
    (hw : ∀ w ∈ ws, InSpan portSpace (seed :: gs) w) :
    ¬ InSpan portSpace gs seed := by
  intro hseed
  have h (w) (hw' : w ∈ ws) : InSpan portSpace gs w := by
    apply inSpan_mono portSpace (seed :: gs) _ (hw w hw')
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hseed
    · exact inSpan_mem portSpace gs hx
  exact (Nat.not_le_of_lt hn) (pivots_le_length portSpace gs ws
    (fun j x => shadow x j) (fun j => congrFun h0 j)
    (fun j x y => congrFun (ha x y) j) hp h)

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

/-- On a capacity-tight step, reserve the future head product as a separate
    seed. A producer already in the live span stays in the live span itself. -/
theorem seeded_step_keeps_producer (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (shadow : (Nat → Bool) → (Nat → Bool))
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (seed : Nat → Bool) (ws : List (Nat → Bool))
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (hbefore : (cutValues project m (i :: tail) outs).length < ws.length)
    (hafter : (cutValues project next tail outs).length < ws.length)
    (hw : ∀ w ∈ ws, InSpan portSpace
      ((seed :: cutValues project next tail outs).map shadow) w)
    (hgate : isMulInst i = true → instDst i ∈ liveTau tail outs →
      shadow (project ((memGet next (instDst i)).getD [])) = portSpace.zero)
    {x : Nat → Bool} (hx : InSpan portSpace (cutValues project m (i :: tail) outs) x) :
    InSpan portSpace (cutValues project next tail outs) x := by
  let before := cutValues project m (i :: tail) outs
  let after := cutValues project next tail outs
  let ev := fun j x => shadow x j
  have ez : ∀ j, ev j portSpace.zero = false := fun j => congrFun h0 j
  have ea : ∀ j x y, ev j (portSpace.add x y) = bxor (ev j x) (ev j y) :=
    fun j x y => congrFun (ha x y) j
  obtain ⟨ls, hl, hls, hps⟩ := lift_witnesses shadow h0 ha (seed :: after) ws hp hw
  have hb : before.length < ls.length := by simpa only [hl] using hbefore
  have hf : after.length < ls.length := by simpa only [hl] using hafter
  have hprod (hm : isMulInst i = true) (hd : instDst i ∈ liveTau tail outs) :
      project ((memGet next (instDst i)).getD []) = portSpace.zero := by
    have hm' : project ((memGet next (instDst i)).getD []) ∈ after :=
      List.mem_map.mpr ⟨instDst i, hd, rfl⟩
    exact invisible_at_tight_cut portSpace (seed :: after) ls ev ez ea hps
      (by simpa using Nat.succ_le_of_lt hf) hls (inSpan_mem portSpace _ (List.Mem.tail _ hm'))
      (fun j _ => congrFun (hgate hm hd) j)
  have move : ∀ v ∈ after, InSpan portSpace before v :=
    transition_span project hz hadd hsub i tail outs hs hprod
  have aug (v) (hv : v ∈ seed :: after) : InSpan portSpace (seed :: before) v := by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact inSpan_mem portSpace _ (List.Mem.head _)
    · exact inSpan_mono portSpace before
        (fun y hy => inSpan_mem portSpace _ (List.Mem.tail _ hy)) (move v hv)
  have ls_before (w) (h : w ∈ ls) : InSpan portSpace (seed :: before) w :=
    inSpan_mono portSpace (seed :: after) aug (hls w h)
  have x_aug : InSpan portSpace (seed :: after) x :=
    inSpan_mono portSpace ls hls (tight_cut_span portSpace (seed :: before) ls ev ez ea hps
      (by simpa using Nat.succ_le_of_lt hb) ls_before
      (inSpan_mono portSpace before
        (fun y hy => inSpan_mem portSpace _ (List.Mem.tail _ hy)) hx))
  rcases span_cons_split seed x after x_aug with h | h
  · exact h
  · exfalso
    apply seed_separated shadow h0 ha seed before ls hb hps ls_before
    have hh := inSpan_add portSpace before (inSpan_mono portSpace after move h) hx
    rwa [portSpace.add_assoc, portSpace.add_self, portSpace.add_zero] at hh


/-- Transport a live producer through a window on the original trace, with a
    fixed future product reserved as one independently observed seed. -/
theorem seeded_window_keeps_producer (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (shadow : (Nat → Bool) → (Nat → Bool))
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (seed : Nat → Bool) (ws : List (Nat → Bool))
    (hp : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (win tail : List Inst) (outs : List Nat) {m f : Mem} {c cf : Nat}
    (hr : runOps m c win = some (f,cf))
    (cert : ∀ front i rest m₁ m₂ c₁ c₂,
      win = front ++ i :: rest → runOps m c front = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) →
      (cutValues project m₁ (i :: (rest ++ tail)) outs).length < ws.length ∧
      (cutValues project m₂ (rest ++ tail) outs).length < ws.length ∧
      (∀ w ∈ ws, InSpan portSpace
        ((seed :: cutValues project m₂ (rest ++ tail) outs).map shadow) w) ∧
      (isMulInst i = true → instDst i ∈ liveTau (rest ++ tail) outs →
        shadow (project ((memGet m₂ (instDst i)).getD [])) = portSpace.zero))
    {x : Nat → Bool} (hx : InSpan portSpace (cutValues project m (win ++ tail) outs) x) :
    InSpan portSpace (cutValues project f tail outs) x := by
  induction win generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact hx
  | cons i win ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next,nc⟩ := state
      rw [hs] at hr
      obtain ⟨hb,hf,hw,hi⟩ := cert [] i win m next c nc rfl rfl hs
      have hx' := seeded_step_keeps_producer project hz hadd hsub shadow h0 ha seed ws hp
        i (win ++ tail) outs hs hb hf hw hi hx
      apply ih hr _ hx'
      intro front j rest m₁ m₂ c₁ c₂ he hrun hstep
      exact cert (i :: front) j rest m₁ m₂ c₁ c₂ (by simp [he])
        (by simpa only [runOps,hs] using hrun) hstep

open RankLossPivots SuffixTrace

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

/-- At any boundary before the first head, the 32 pure directions and four
    output contractions are observed from the live cells and the head seed.
    Products of dead versions in this suffix consume no seed. -/
theorem first_loss_cut_witnesses (p : Program)
    (post : List Inst) {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (hfull : ∀ i : Fin 32, InSpan linXorMod (pureReads m post) (unitVec i))
    (seed : Nat → Bool)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → instDst i ∈ liveAt rest p.outputs →
      MulPorts (rankLossProjection dual coord) [seed] i m₁ m₂) :
    ∀ w ∈ witnesses, InSpan portSpace
      (seed :: cutValues (rankLossProjection dual coord) m post p.outputs) w := by
  let project := rankLossProjection dual coord
  let gs := seed :: cutValues project m post p.outputs
  obtain ⟨hf,hrds⟩ := replay_live_ports project (rankLossProjection_add dual coord ha)
    (rankLossProjection_sub dual coord ha) [seed] gs (by simp [gs]) post p.outputs hr hgate
    (by
      intro a h aVal hav
      exact inSpan_mem portSpace gs (List.Mem.tail _
        (List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr h, by simp [hav]⟩)))
  exact witnesses_span p hc dual coord row col hp _ hfull gs
    (pure_read_ports dual hz coord hr gs hrds) hf

/-- A later full set of pure reads is already available as a demand at each
    earlier cut. This uses the actual read-before-write states. -/
theorem pure_reads_span_before (win tail : List Inst) {m next : Mem} {c nc : Nat}
    (hr : runOps m c win = some (next,nc)) {x : LinVec}
    (hx : InSpan linXorMod (pureReads next tail) x) :
    InSpan linXorMod (pureReads m (win ++ tail)) x := by
  induction win generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact hx
  | cons i win ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨mid,mc⟩ := state
      rw [hs] at hr
      rw [List.cons_append, pureReads_cons hs]
      exact inSpan_mono linXorMod _
        (fun _ hy => inSpan_mem linXorMod _ (List.mem_append_right _ hy)) (ih hr)


private theorem run_join {m n f : Mem} {c d cf : Nat} {pre tail : List Inst}
    (hp : runOps m c pre = some (n,d)) (ht : runOps n d tail = some (f,cf)) :
    runOps m c (pre ++ tail) = some (f,cf) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    exact ht
  | cons i pre ih =>
    simp only [runOps, List.cons_append] at hp ⊢
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some state =>
      obtain ⟨next,nc⟩ := state
      rw [hs] at hp
      exact ih hp

/-- The last observed live prefix producer is carried to the first loss in
    the full port space. Only its observations, and those of the intervening
    writes, need to be tested by the first-loss contraction. -/
theorem last_prefix_producer_at_first_loss (p : Program) (hvalid : ValidMatmul4x4 p)
    (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (shadow : (Nat → Bool) → (Nat → Bool))
    (h0 : shadow portSpace.zero = portSpace.zero)
    (ha : ∀ x y, shadow (portSpace.add x y) = portSpace.add (shadow x) (shadow y))
    (dual : LinVec → Bool) (hdz : dual vZero = false)
    (hda : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (coherent : ∀ v, shadow (project v) = rankLossProjection dual coord v)
    (win post : List Inst) {m n f : Mem} {c d cf : Nat}
    (hwin : runOps m c win = some (n,d)) (hpost : runOps n d post = some (f,cf))
    (hfull : ∀ i : Fin 32, InSpan linXorMod (pureReads n post) (unitVec i))
    (seed : Nat → Bool)
    (hgate : ∀ front i rest m₁ m₂ c₁ c₂,
      win ++ post = front ++ i :: rest → runOps m c front = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → instDst i ∈ liveAt rest p.outputs →
      isMulInst i = true → ∀ v, memGet m₂ (instDst i) = some v →
      rankLossProjection dual coord v =
        (if front.length = win.length then shadow seed else portSpace.zero))
    (pfx : List Inst) (hops : p.ops = pfx ++ (win ++ post))
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pfx = some (m,c))
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10)
    (addr : Nat) (alive : addr ∈ liveTau (win ++ post) p.outputs)
    (v : Poly) (hv : memGet m addr = some v) :
    InSpan portSpace (cutValues project n post p.outputs) (project v) := by
  obtain ⟨_,_,_,f',cf',hr',hcol⟩ := unpack_valid p hvalid
  have hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf) :=
    hops ▸ run_join hpre (run_join hwin hpost)
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl,rfl⟩ := hr'
  have hout := (collectOutputs_props p.outputs hcol).2.1
  have width (front rest : List Inst) (heq : win ++ post = front ++ rest) :
      (liveTau rest p.outputs).length ≤ 35 := by
    obtain ⟨m',c',_,hrest⟩ := runOps_append front rest
      (show runOps m c (front ++ rest) = some (f,cf) from heq ▸ run_join hwin hpost)
    have hreads := suffix_exit_reads_ge 25 p rest hrest hout
    have hs : p.ops = (pfx ++ front) ++ rest := by rw [hops, heq, List.append_assoc]
    unfold opsReadsAbove at budget
    rw [hs, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs] at budget
    omega
  apply seeded_window_keeps_producer project hz hadd hsub shadow h0 ha seed witnesses
    (fun i j hi hj => witnesses_pivot i j (by simpa only [witnesses_len] using hi)
      (by simpa only [witnesses_len] using hj))
    win post p.outputs hwin _ (inSpan_mem portSpace _
      (List.mem_map.mpr ⟨addr,alive,by simp [hv]⟩))
  intro front i rest m₁ m₂ c₁ c₂ hsplit hs hi
  have e₁ : win ++ post = front ++ i :: (rest ++ post) := by
    rw [hsplit, List.append_assoc]; rfl
  have e₂ : win ++ post = (front ++ [i]) ++ (rest ++ post) := by
    simpa only [List.append_assoc, List.singleton_append] using e₁
  have hs₂ : runOps m c (front ++ [i]) = some (m₂,c₂) :=
    run_join hs (by simp only [runOps,hi])
  have runwin : runOps m₂ c₂ rest = some (n,d) := by
    obtain ⟨m', c', h, hrest⟩ := runOps_append (front ++ [i]) rest
      (show runOps m c ((front ++ [i]) ++ rest) = some (n,d) by
        simpa only [List.append_assoc, List.singleton_append, ← hsplit] using hwin)
    rw [hs₂, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact hrest
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [cutValues, List.length_map, witnesses_len] using Nat.lt_succ_of_le (width _ _ e₁)
  · simpa only [cutValues, List.length_map, witnesses_len] using Nat.lt_succ_of_le (width _ _ e₂)
  · have observe : (seed :: cutValues project m₂ (rest ++ post) p.outputs).map shadow =
        shadow seed :: cutValues (rankLossProjection dual coord) m₂ (rest ++ post) p.outputs := by
      simp [cutValues, List.map_map, Function.comp_def, coherent]
    rw [observe]
    exact first_loss_cut_witnesses p _ (run_join runwin hpost) hcol dual hdz hda row col coord hp
      (fun u => pure_reads_span_before rest post runwin (hfull u)) (shadow seed) (by
        intro pre j tail m₃ m₄ c₃ c₄ eq hr hst hl hm x hx
        have eq' : win ++ post = ((front ++ [i]) ++ pre) ++ j :: tail := by
          simpa only [List.append_assoc, eq] using e₂
        rw [hgate _ _ _ _ _ _ _ eq' (run_join hs₂ hr) hst hl hm x hx]
        split
        · exact inSpan_mem portSpace _ (by simp)
        · exact inSpan_zero portSpace _)
  · intro hm hl
    cases hx : memGet m₂ (instDst i) with
    | none => simp only [Option.getD, hz, h0]
    | some x =>
      have hlen : front.length ≠ win.length := by
        rw [hsplit]
        simp
      simpa only [hx, Option.getD, coherent, ite_eq_right hlen] using
        hgate _ _ _ _ _ _ _ e₁ hs hi ((mem_dedupNat _).mp hl) hm x hx


/-- At a width-tight head, an observation that sees the sole evicted version
    and annihilates the surviving span ensures that every old combination
    annihilated by that observation survives the head. -/
theorem producer_survives_head_eviction (project : Poly → Nat → Bool)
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

end Matmul4x4.Proofs.LastLiveProducer
