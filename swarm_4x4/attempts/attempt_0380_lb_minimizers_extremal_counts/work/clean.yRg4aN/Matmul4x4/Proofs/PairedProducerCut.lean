import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.PairedProducerCut

open Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse LoomisWhitney
open CutwidthM1 DependencyPaths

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

abbrev Grid := Fin 4 → Fin 4 → Bool

def outer (r b : Fin 4 → Bool) : Grid := fun i j => r i && b j
def gridZero : Grid := fun _ _ => false
def gridAdd (a b : Grid) : Grid := fun i j => bxor (a i j) (b i j)
def gridScale (e : Bool) (a : Grid) : Grid := fun i j => e && a i j
def rowAdd (r s : Fin 4 → Bool) : Fin 4 → Bool := fun i => bxor (r i) (s i)

def PairedEnvelope (r s : Fin 4 → Bool) (seed x y : Grid) : Prop :=
  ∃ b e, x = outer r b ∧ y = gridAdd (outer s b) (gridScale e seed)

private theorem envelope_zero (r s : Fin 4 → Bool) (seed : Grid) :
    PairedEnvelope r s seed gridZero gridZero :=
  ⟨fun _ => false, false, by funext i j; simp [gridZero, outer],
    by funext i j; simp [gridZero, gridAdd, gridScale, outer, bxor]⟩

private theorem envelope_add {r s : Fin 4 → Bool} {seed x y x' y' : Grid}
    (h : PairedEnvelope r s seed x y)
    (h' : PairedEnvelope r s seed x' y') :
    PairedEnvelope r s seed (gridAdd x x') (gridAdd y y') := by
  obtain ⟨b,e,rfl,rfl⟩ := h
  obtain ⟨c,f,rfl,rfl⟩ := h'
  refine ⟨rowAdd b c, bxor e f, ?_, ?_⟩
  · funext i j
    simp only [gridAdd, outer, rowAdd]
    cases r i <;> cases b j <;> cases c j <;> rfl
  · funext i j
    simp only [gridAdd, outer, rowAdd, gridScale]
    cases s i <;> cases b j <;> cases c j <;> cases e <;> cases f <;> cases seed i j <;> rfl

private theorem envelope_span {V : Type} (M : XorMod V) (ws : List V)
    (first second : V → Grid) (r s : Fin 4 → Bool) (seed : Grid)
    (hz : first M.zero = gridZero ∧ second M.zero = gridZero)
    (ha : ∀ x y, first (M.add x y) = gridAdd (first x) (first y) ∧
      second (M.add x y) = gridAdd (second x) (second y))
    (hw : ∀ w ∈ ws, PairedEnvelope r s seed (first w) (second w))
    {v : V} (hv : InSpan M ws v) :
    PairedEnvelope r s seed (first v) (second v) := by
  obtain ⟨mask,_,rfl⟩ := hv
  clear ‹mask < pow2 ws.length›
  induction ws generalizing mask with
  | nil => simpa only [comb, hz.1, hz.2] using envelope_zero r s seed
  | cons w ws ih =>
    simp only [comb]
    have hrest := ih (fun x hx => hw x (List.Mem.tail _ hx)) (mask / 2)
    split
    · rw [(ha _ _).1, (ha _ _).2]
      exact envelope_add (hw _ (List.Mem.head _)) hrest
    · exact hrest

private theorem residue {r s b : Fin 4 → Bool} {seed : Grid} {e : Bool}
    (hb : ∃ j, b j = true) (hs : ∃ i, s i = true) (hrs : ∃ i, rowAdd r s i = true)
    (h : gridAdd (outer s b) (gridScale e seed) = gridZero ∨
         gridAdd (outer s b) (gridScale e seed) = outer r b) :
    seed = outer s b ∨ seed = outer (rowAdd r s) b := by
  obtain ⟨j,hj⟩ := hb
  rcases h with h | h <;> cases e
  · obtain ⟨i,hi⟩ := hs
    have h' := congrFun (congrFun h i) j
    simp [gridAdd, gridScale, outer, gridZero, hi, hj, bxor] at h'
  · left
    funext i k
    have h' := congrFun (congrFun h i) k
    cases hsi : s i <;> cases hbk : b k <;> cases hsk : seed i k <;>
      simp_all [gridAdd, gridScale, outer, gridZero, bxor]
  · obtain ⟨i,hi⟩ := hrs
    have h' := congrFun (congrFun h i) j
    cases hri : r i <;> cases hsi : s i <;> simp_all [gridAdd, gridScale, outer, rowAdd, bxor]
  · right
    funext i k
    have h' := congrFun (congrFun h i) k
    cases r i <;> cases hsi : s i <;> cases hbk : b k <;> cases hsk : seed i k <;>
      simp_all [gridAdd, gridScale, outer, rowAdd, bxor]

private theorem outer_right_eq {r s b c : Fin 4 → Bool}
    (hr : ∃ i, r i = true) (hb : ∃ j, b j = true) (h : outer r b = outer s c) :
    b = c := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := hb
  have h' := congrFun (congrFun h i) j
  simp only [outer, hi, hj, Bool.and_self] at h'
  have hs := (Bool.and_eq_true_iff.mp h'.symm).1
  funext k
  simpa only [outer, hi, hs, Bool.true_and] using congrFun (congrFun h i) k

private theorem dependent_signatures {r s : Fin 4 → Bool} {seed x y x' y' : Grid}
    (hs : ∃ i, s i = true) (hrs : ∃ i, rowAdd r s i = true)
    (h : PairedEnvelope r s seed x y) (h' : PairedEnvelope r s seed x' y')
    (hx : x ≠ gridZero) (hx' : x' ≠ gridZero)
    (hy : y = gridZero ∨ y = x) (hy' : y' = gridZero ∨ y' = x') :
    x = x' := by
  obtain ⟨b,e,rfl,rfl⟩ := h
  obtain ⟨c,f,rfl,rfl⟩ := h'
  have nz : ∀ d, outer r d ≠ gridZero → ∃ j, d j = true := by
    intro d hd
    classical
    by_cases h : ∃ j, d j = true
    · exact h
    · exfalso
      apply hd
      funext i j
      cases he : d j
      · simp [outer, he, gridZero]
      · exact False.elim (h ⟨j,he⟩)
  have h0 := residue (nz b hx) hs hrs hy
  have h1 := residue (nz c hx') hs hrs hy'
  have hbc : b = c := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact outer_right_eq hs (nz b hx) (h0.symm.trans h1)
    · exact outer_right_eq hs (nz b hx) (h0.symm.trans h1)
    · exact outer_right_eq hrs (nz b hx) (h0.symm.trans h1)
    · exact outer_right_eq hrs (nz b hx) (h0.symm.trans h1)
  rw [hbc]

/-- An independent cut basis with a paired output envelope and only one
    fresh quadratic signature cannot carry two distinct dependent signatures. -/
theorem paired_producers_exceed_basis {V : Type} (M : XorMod V) (gs ws : List V)
    (ev : Nat → V → Bool)
    (hev0 : ∀ j, ev j M.zero = false)
    (heva : ∀ j x y, ev j (M.add x y) = bxor (ev j x) (ev j y))
    (hp : ∀ i j, i < ws.length → j < ws.length → ev j (nthDef M.zero ws i) = (i == j))
    (hspan : ∀ w ∈ ws, InSpan M gs w)
    (first second : V → Grid) (r s : Fin 4 → Bool) (seed : Grid)
    (hz : first M.zero = gridZero ∧ second M.zero = gridZero)
    (ha : ∀ x y, first (M.add x y) = gridAdd (first x) (first y) ∧
      second (M.add x y) = gridAdd (second x) (second y))
    (hw : ∀ w ∈ ws, PairedEnvelope r s seed (first w) (second w))
    (hs : ∃ i, s i = true) (hrs : ∃ i, rowAdd r s i = true)
    (u v : V) (hu : InSpan M gs u) (hv : InSpan M gs v)
    (hu0 : first u ≠ gridZero) (hv0 : first v ≠ gridZero)
    (huv : first u ≠ first v)
    (hdu : second u = gridZero ∨ second u = first u)
    (hdv : second v = gridZero ∨ second v = first v) :
    ws.length < gs.length := by
  by_cases hn : gs.length ≤ ws.length
  · exfalso
    apply huv
    have henv : ∀ x, InSpan M gs x → PairedEnvelope r s seed (first x) (second x) :=
      fun _ hx => envelope_span M ws first second r s seed hz ha hw
        (tight_cut_span M gs ws ev hev0 heva hp hn hspan hx)
    exact dependent_signatures hs hrs (henv u hu) (henv v hv) hu0 hv0 hdu hdv
  · omega

/-- A cut with 36 independently observed demands, counting its one fresh
    product, needs eleven above-25 reads when the paired producer obstruction
    applies. Replay uses the original instruction operands and destinations. -/
theorem paired_cut_reads (p : Program) (pre post : List Inst) (hops : p.ops = pre ++ post)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (headSeed : Nat → Bool)
    (hgate : ∀ front i rest m₁ m₂ c₁ c₂,
      post = front ++ i :: rest → runOps m c front = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project [headSeed] i m₁ m₂)
    (ws : List (Nat → Bool)) (hlen : ws.length = 36)
    (ev : Nat → (Nat → Bool) → Bool)
    (hev0 : ∀ j, ev j portSpace.zero = false)
    (heva : ∀ j x y, ev j (portSpace.add x y) = bxor (ev j x) (ev j y))
    (hp : ∀ i j, i < ws.length → j < ws.length →
      ev j (nthDef portSpace.zero ws i) = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
      headSeed ∈ gs →
      (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
      (∀ front i rest m₁ c₁ a v, post = front ++ i :: rest →
        runOps m c front = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
      ∀ w ∈ ws, InSpan portSpace gs w)
    (first second : (Nat → Bool) → Grid) (r s : Fin 4 → Bool) (seed : Grid)
    (hz : first portSpace.zero = gridZero ∧ second portSpace.zero = gridZero)
    (ha : ∀ x y, first (portSpace.add x y) = gridAdd (first x) (first y) ∧
      second (portSpace.add x y) = gridAdd (second x) (second y))
    (hw : ∀ w ∈ ws, PairedEnvelope r s seed (first w) (second w))
    (hs : ∃ i, s i = true) (hrs : ∃ i, rowAdd r s i = true)
    (u v : Nat → Bool)
    (hu : InSpan portSpace ((liveTau post p.outputs).map
      (fun a => project ((memGet m a).getD []))) u)
    (hv : InSpan portSpace ((liveTau post p.outputs).map
      (fun a => project ((memGet m a).getD []))) v)
    (hu0 : first u ≠ gridZero) (hv0 : first v ≠ gridZero)
    (huv : first u ≠ first v)
    (hdu : second u = gridZero ∨ second u = first u)
    (hdv : second v = gridZero ∨ second v = first v) :
    11 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p := by
  let live := (liveTau post p.outputs).map (fun a => project ((memGet m a).getD []))
  let gs := live ++ [headSeed]
  have hse : headSeed ∈ gs := List.mem_append_right _ (by simp)
  obtain ⟨hf,hrds⟩ := replay_ports project hadd hsub [headSeed] gs
    (fun _ h => List.mem_append_right _ h) post p.outputs hr hgate (by
      intro a ha w hw'
      exact inSpan_mem portSpace gs (List.mem_append_left _
        (List.mem_map.mpr ⟨a,(mem_dedupNat _).mpr ha,by simp [hw']⟩)))
  have hcarry : ∀ x, InSpan portSpace live x → InSpan portSpace gs x :=
    fun _ => inSpan_mono portSpace live
      (fun _ h => inSpan_mem portSpace gs (List.mem_append_left _ h))
  have hdim := paired_producers_exceed_basis portSpace gs ws ev hev0 heva hp
    (hcert gs hse hf hrds) first second r s seed hz ha hw hs hrs
    u v (hcarry _ hu) (hcarry _ hv) hu0 hv0 huv hdu hdv
  have hcharge := suffix_exit_reads_ge 25 p post hr hout
  simp only [gs, live, List.length_map, List.length_append, List.length_cons,
    List.length_nil, hlen] at hdim
  unfold opsReadsAbove
  rw [hops, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  omega

/-- Contract an alternating quadratic form against an additive functional. -/
def contract (dual : LinVec → Bool) (q : QuadForm) : LinVec :=
  fun j => dual (iota q j)

private theorem dual_scale (dual : LinVec → Bool) (hz : dual vZero = false)
    (e : Bool) (v : LinVec) : dual (vScale e v) = (e && dual v) := by
  cases e
  · rw [show vScale false v = vZero by funext j; rfl]
    exact hz
  · rw [show vScale true v = v by funext j; simp [vScale]]
    rfl

theorem contract_wedge (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : LinVec) :
    contract dual (wedge x y) =
      vAdd (vScale (dual x) y) (vScale (dual y) x) := by
  funext j
  simp only [contract, iota_wedge, ha, dual_scale dual hz, vScale, vAdd]
  rw [Bool.and_comm (x j), Bool.and_comm (y j), bxor_comm]

/-- When the cross evaluation vanishes, the two contracted rows of a
    producer wedge are dependent even if the operands mix A and B. -/
theorem wedge_contract_dependent (z t : LinVec → Bool)
    (hz : z vZero = false) (ht : t vZero = false)
    (hza : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (hta : ∀ x y, t (vAdd x y) = bxor (t x) (t y)) (x y : LinVec)
    (hcross : t (contract z (wedge x y)) = false)
    (hn : contract z (wedge x y) ≠ vZero) :
    contract t (wedge x y) = vZero ∨
      contract t (wedge x y) = contract z (wedge x y) := by
  rw [contract_wedge z hz hza] at hn hcross ⊢
  rw [contract_wedge t ht hta]
  rw [hta, dual_scale t ht, dual_scale t ht] at hcross
  have hzero : vAdd (vScale false y) (vScale false x) = vZero := by funext j; rfl
  generalize z x = a at *
  generalize z y = b at *
  generalize t x = c at *
  generalize t y = d at *
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bxor]

/-- Joint linear and quadratic observations. Both contractions use the same
    coefficient for each cut version. -/
def ports (z t : LinVec → Bool) (l : LinVec) (q : QuadForm) (j : Nat) : Bool :=
  if h : j < 32 then l ⟨j,h⟩
  else if h : j - 32 < 32 then contract z q ⟨j-32,h⟩
  else if h : j - 64 < 32 then contract t q ⟨j-64,h⟩
  else false

def projection (z t : LinVec → Bool) (p : Poly) : Nat → Bool :=
  ports z t (lOfPoly p) (qOfPoly p)

theorem ports_zero (z t : LinVec → Bool) (hz : z vZero = false) (ht : t vZero = false) :
    ports z t vZero qZero = portSpace.zero := by
  funext j
  unfold ports
  split
  · rfl
  split
  · exact hz
  split
  · exact ht
  · rfl

theorem ports_add (z t : LinVec → Bool)
    (hz : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (ht : ∀ x y, t (vAdd x y) = bxor (t x) (t y))
    (l l' : LinVec) (q q' : QuadForm) :
    ports z t (vAdd l l') (qAdd q q') =
      portSpace.add (ports z t l q) (ports z t l' q') := by
  funext j
  change ports z t (vAdd l l') (qAdd q q') j =
    bxor (ports z t l q j) (ports z t l' q' j)
  simp only [ports]
  split
  · rfl
  split
  · exact hz _ _
  split
  · exact ht _ _
  · rfl

theorem projection_add (z t : LinVec → Bool)
    (hz : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (ht : ∀ x y, t (vAdd x y) = bxor (t x) (t y)) (p q : Poly) :
    projection z t (polyAdd p q) = portSpace.add (projection z t p) (projection z t q) := by
  simpa only [projection, lOfPoly_polyAdd, qOfPoly_polyAdd] using
    ports_add z t hz ht (lOfPoly p) (lOfPoly q) (qOfPoly p) (qOfPoly q)

theorem projection_sub (z t : LinVec → Bool)
    (hz : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (ht : ∀ x y, t (vAdd x y) = bxor (t x) (t y)) (p q : Poly) :
    projection z t (polySub p q) = portSpace.add (projection z t p) (projection z t q) := by
  simpa only [projection, lOfPoly_polySub, qOfPoly_polySub] using
    ports_add z t hz ht (lOfPoly p) (lOfPoly q) (qOfPoly p) (qOfPoly q)

def aCoord (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
def bCoord (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

/-- Read one of the contractions as a 4×4 grid with the shared-factor
    coordinate first. The A-side grid is transposed for B-side duals. -/
def gridPort (offset : Nat) (onB : Bool) (v : Nat → Bool) : Grid :=
  fun k i => v (offset + (if onB then bCoord k i else aCoord i k).val)

theorem gridPort_zero (offset : Nat) (onB : Bool) :
    gridPort offset onB portSpace.zero = gridZero := rfl

theorem gridPort_add (offset : Nat) (onB : Bool) (x y : Nat → Bool) :
    gridPort offset onB (portSpace.add x y) =
      gridAdd (gridPort offset onB x) (gridPort offset onB y) := rfl

theorem first_grid (z t : LinVec → Bool) (l : LinVec) (q : QuadForm) (onB : Bool) :
    gridPort 32 onB (ports z t l q) =
      fun k i => contract z q (if onB then bCoord k i else aCoord i k) := by
  funext k i
  let a := if onB then bCoord k i else aCoord i k
  change ports z t l q (32+a.val) = contract z q a
  simp [ports, show ¬ 32+a.val < 32 by omega, a.isLt]

theorem second_grid (z t : LinVec → Bool) (l : LinVec) (q : QuadForm) (onB : Bool) :
    gridPort 64 onB (ports z t l q) =
      fun k i => contract t q (if onB then bCoord k i else aCoord i k) := by
  funext k i
  let a := if onB then bCoord k i else aCoord i k
  change ports z t l q (64+a.val) = contract t q a
  simp [ports, show ¬ 64+a.val < 32 by omega,
    show ¬ 64+a.val-32 < 32 by omega, a.isLt]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem output_column_B :
    ∀ i j k u : Fin 4, iota (cOut i j) (bCoord k u) =
      (if u = j then unitVec (aCoord i k) else vZero) := by
  intro i j k u
  funext x
  revert i j k u x
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem output_column_A :
    ∀ i j k u : Fin 4, iota (cOut i j) (aCoord u k) =
      (if u = i then unitVec (bCoord k j) else vZero) := by
  intro i j k u
  funext x
  revert i j k u x
  decide

/-- Shared-factor duals produce a paired output grid with the same column
    coefficients in both contractions. -/
theorem output_envelope (z t : LinVec → Bool) (onB : Bool)
    (hz : z vZero = false) (ht : t vZero = false)
    (common r s : Fin 4 → Bool)
    (h : ∀ i k, z (unitVec (if onB then aCoord i k else bCoord k i)) = (common i && r k) ∧
      t (unitVec (if onB then aCoord i k else bCoord k i)) = (common i && s k))
    (i j : Fin 4) (seed : Grid) :
    PairedEnvelope r s seed
      (gridPort 32 onB (ports z t vZero (cOut i j)))
      (gridPort 64 onB (ports z t vZero (cOut i j))) := by
  rw [first_grid, second_grid]
  let b := fun u => if onB then common i && (u == j) else common j && (u == i)
  refine ⟨b,false,?_,?_⟩
  · funext k u
    cases onB
    · by_cases hj : u = i
      · have h' := (h j k).1
        simpa [contract, output_column_A, b, outer, hj, Bool.and_comm] using h'
      · simp [contract, output_column_A, b, outer, hj, hz]
    · by_cases hj : u = j
      · have h' := (h i k).1
        simpa [contract, output_column_B, b, outer, hj, Bool.and_comm] using h'
      · simp [contract, output_column_B, b, outer, hj, hz]
  · funext k u
    cases onB
    · by_cases hj : u = i
      · have h' := (h j k).2
        simpa [contract, output_column_A, b, gridAdd, gridScale, outer, hj, Bool.and_comm, bxor_false] using h'
      · simp [contract, output_column_A, b, gridAdd, gridScale, outer, hj, ht, bxor_false]
    · by_cases hj : u = j
      · have h' := (h i k).2
        simpa [contract, output_column_B, b, gridAdd, gridScale, outer, hj, Bool.and_comm, bxor_false] using h'
      · simp [contract, output_column_B, b, gridAdd, gridScale, outer, hj, ht, bxor_false]


/-- An actual nonzero wedge loses its contraction only when both operand
    evaluations vanish. -/
theorem contraction_zero_iff (z : LinVec → Bool)
    (hz : z vZero = false) (ha : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (x y : LinVec) (hprod : wedge x y ≠ qZero) :
    contract z (wedge x y) = vZero ↔ z x = false ∧ z y = false := by
  rw [contract_wedge z hz ha]
  cases hx : z x <;> cases hy : z y
  · have hzero : vAdd (vScale false y) (vScale false x) = vZero := by funext j; rfl
    simp [hzero]
  · simp
    intro h
    have hx0 : x = vZero := by
      funext j
      have hj := congrFun h j
      simpa [vAdd, vScale, vZero, false_bxor] using hj
    apply hprod
    funext i j
    simp [hx0, wedge, qZero, vZero, bxor]
  · simp
    intro h
    have hy0 : y = vZero := by
      funext j
      have hj := congrFun h j
      simpa [vAdd, vScale, vZero, bxor_false] using hj
    apply hprod
    funext i j
    simp [hy0, wedge, qZero, vZero, bxor]
  · simp
    intro h
    have hxy : x = y := by
      funext j
      have hj := congrFun h j
      change bxor (y j) (x j) = false at hj
      cases hxj : x j <;> cases hyj : y j <;> simp_all [bxor]
    exact hprod (hxy ▸ wedge_self y)

private theorem product_projection_zero (z t : LinVec → Bool)
    (hz : z vZero = false) (ht : t vZero = false)
    (hza : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (hta : ∀ x y, t (vAdd x y) = bxor (t x) (t y))
    {m next : Mem} {c nc d s u : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c (.mul d s u) = some (next,nc))
    (hk : ∀ x y w, memGet m s = some x → memGet m u = some y →
      polyMulChecked x y = some w → qOfPoly w ≠ qZero →
      (z (lOfPoly x) = false ∧ z (lOfPoly y) = false) ∧
      (t (lOfPoly x) = false ∧ t (lOfPoly y) = false))
    {v : Poly} (hv : memGet next d = some v) :
    projection z t v = portSpace.zero := by
  obtain ⟨x,y,w,hx,hy,hm,rfl⟩ := stepInst_mul_inv hs
  simp only [memGet_memSet_eq, Option.some.injEq] at hv
  subst v
  obtain ⟨_,hl,hq,_⟩ := polyMulChecked_props (hd _ _ hx) (hd _ _ hy) hm
  by_cases h0 : qOfPoly w = qZero
  · rw [projection, hl, h0, ports_zero _ _ hz ht]
  · obtain ⟨hzk,htk⟩ := hk x y w hx hy hm h0
    have hq' : wedge (lOfPoly x) (lOfPoly y) ≠ qZero := by rwa [← hq]
    have hz' := (contraction_zero_iff z hz hza _ _ hq').2 hzk
    have ht' := (contraction_zero_iff t ht hta _ _ hq').2 htk
    funext j
    simp only [projection, hl, hq, ports, hz', ht', vZero, portSpace]
    split <;> simp

/-- Only productive later multiplications need their operand evaluations
    checked. Recomputations are checked at their own instruction. -/
theorem paired_suffix_gates (z t : LinVec → Bool)
    (hz : z vZero = false) (ht : t vZero = false)
    (hza : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (hta : ∀ x y, t (vAdd x y) = bxor (t x) (t y))
    (head : Inst) (tail : List Inst) {m next : Mem} {c nc : Nat}
    (hhead : stepInst m c head = some (next,nc))
    (hd : ∀ a v, memGet next a = some v → ValidDeg v)
    (hk : ∀ front rest m₁ cb d s u x y w,
      tail = front ++ .mul d s u :: rest → runOps next nc front = some (m₁,cb) →
      memGet m₁ s = some x → memGet m₁ u = some y →
      polyMulChecked x y = some w → qOfPoly w ≠ qZero →
      (z (lOfPoly x) = false ∧ z (lOfPoly y) = false) ∧
      (t (lOfPoly x) = false ∧ t (lOfPoly y) = false)) :
    ∀ front i rest m₁ m₂ c₁ c₂, head :: tail = front ++ i :: rest →
      runOps m c front = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts (projection z t)
        [projection z t ((memGet next (instDst head)).getD [])] i m₁ m₂ := by
  intro front i rest m₁ m₂ c₁ c₂ he hr hs
  cases front with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    rw [hhead, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl⟩ := hs
    intro _ v hv
    exact inSpan_mem portSpace _ (by simp [hv])
  | cons q front =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    simp only [runOps,hhead] at hr
    have hd' := runOps_preserves_validDeg front hr hd
    intro hm v hv
    cases i with
    | mul d s u =>
      rw [product_projection_zero z t hz ht hza hta hd' hs
        (hk front rest m₁ c₁ d s u · · · he hr) hv]
      exact inSpan_zero portSpace _
    | add | sub | copy => contradiction

theorem wedge_grid_dependent (z t : LinVec → Bool) (onB : Bool)
    (hz : z vZero = false) (ht : t vZero = false)
    (hza : ∀ x y, z (vAdd x y) = bxor (z x) (z y))
    (hta : ∀ x y, t (vAdd x y) = bxor (t x) (t y))
    (x y : LinVec) (hcross : t (contract z (wedge x y)) = false)
    (hn : gridPort 32 onB (ports z t vZero (wedge x y)) ≠ gridZero) :
    gridPort 64 onB (ports z t vZero (wedge x y)) = gridZero ∨
    gridPort 64 onB (ports z t vZero (wedge x y)) =
      gridPort 32 onB (ports z t vZero (wedge x y)) := by
  have hn' : contract z (wedge x y) ≠ vZero := by
    intro he
    apply hn
    rw [first_grid, he]
    rfl
  rcases wedge_contract_dependent z t hz ht hza hta x y hcross hn' with h | h
  · left
    rw [second_grid, h]
    rfl
  · right
    rw [first_grid, second_grid, h]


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
      obtain ⟨hfinal,_⟩ := replay_ports project hadd hsub [] gs (by simp)
        [i] [instDst i] (m := m) (f := next) (c := c) (cf := nc)
        (by simp only [runOps, hs]) (by
          intro front op rest m₁ m₂ c₁ c₂ hop hrun hstep hmul x hx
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

/-- A saturated transition preserves every full prefix combination when
    the one newly written value, if useful, is invisible to the plateau
    observations. This allows unused recomputations even in the window. -/
theorem tight_step_keeps_prefix (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (i : Inst) (tail : List Inst) (outs : List Nat)
    {m next : Mem} {c nc : Nat} (hs : stepInst m c i = some (next,nc))
    (ws : List (Nat → Bool)) (ev : Nat → (Nat → Bool) → Bool)
    (hev0 : ∀ j, ev j portSpace.zero = false)
    (heva : ∀ j x y, ev j (portSpace.add x y) = bxor (ev j x) (ev j y))
    (hp : ∀ j k, j < ws.length → k < ws.length →
      ev k (nthDef portSpace.zero ws j) = (j == k))
    (hbefore : (cutValues project m (i :: tail) outs).length ≤ ws.length)
    (hafter : (cutValues project next tail outs).length ≤ ws.length)
    (hw : ∀ w ∈ ws, InSpan portSpace (cutValues project next tail outs) w)
    (hinvisible : isMulInst i = true → ∀ j, j < ws.length →
      ev j (project ((memGet next (instDst i)).getD [])) = false)
    {v : Nat → Bool} (hv : InSpan portSpace (cutValues project m (i :: tail) outs) v) :
    InSpan portSpace (cutValues project next tail outs) v := by
  have hzero (hm : isMulInst i = true) (hl : instDst i ∈ liveTau tail outs) :
      project ((memGet next (instDst i)).getD []) = portSpace.zero :=
    invisible_at_tight_cut portSpace _ ws ev hev0 heva hp hafter hw
      (inSpan_mem portSpace _ (List.mem_map.mpr ⟨instDst i,hl,rfl⟩)) (hinvisible hm)
  have hmove := transition_span project hz hadd hsub i tail outs hs hzero
  have hw' : ∀ w ∈ ws, InSpan portSpace (cutValues project m (i :: tail) outs) w :=
    fun w h => inSpan_mono portSpace _ hmove (hw w h)
  exact inSpan_mono portSpace ws hw
    (tight_cut_span portSpace _ ws ev hev0 heva hp hbefore hw' hv)


/-- Concatenate saturated steps on the original trace. The observation
    witnesses can change with the operand reads at each cut. -/
theorem tight_window_keeps_prefix (project : Poly → Nat → Bool)
    (hz : project [] = portSpace.zero)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (win tail : List Inst) (outs : List Nat) {m f : Mem} {c cf : Nat}
    (hr : runOps m c win = some (f,cf))
    (hcert : ∀ front i rest m₁ m₂ c₁ c₂,
      win = front ++ i :: rest → runOps m c front = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) →
      ∃ (ws : List (Nat → Bool)) (ev : Nat → (Nat → Bool) → Bool),
        (∀ j, ev j portSpace.zero = false) ∧
        (∀ j x y, ev j (portSpace.add x y) = bxor (ev j x) (ev j y)) ∧
        (∀ j k, j < ws.length → k < ws.length →
          ev k (nthDef portSpace.zero ws j) = (j == k)) ∧
        (cutValues project m₁ (i :: (rest ++ tail)) outs).length ≤ ws.length ∧
        (cutValues project m₂ (rest ++ tail) outs).length ≤ ws.length ∧
        (∀ w ∈ ws, InSpan portSpace (cutValues project m₂ (rest ++ tail) outs) w) ∧
        (isMulInst i = true → ∀ j, j < ws.length →
          ev j (project ((memGet m₂ (instDst i)).getD [])) = false))
    {v : Nat → Bool} (hv : InSpan portSpace (cutValues project m (win ++ tail) outs) v) :
    InSpan portSpace (cutValues project f tail outs) v := by
  induction win generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,_⟩ := hr
    exact hv
  | cons i win ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next,nc⟩ := state
      rw [hs] at hr
      obtain ⟨ws,ev,h0,ha,hp,hbefore,hafter,hw,hi⟩ :=
        hcert [] i win m next c nc rfl rfl hs
      have hv' := tight_step_keeps_prefix project hz hadd hsub i (win ++ tail)
        outs hs ws ev h0 ha hp hbefore hafter hw hi hv
      apply ih hr _ hv'
      intro front j rest m₁ m₂ c₁ c₂ he hrun hstep
      exact hcert (i :: front) j rest m₁ m₂ c₁ c₂ (by simp [he])
        (by simpa only [runOps,hs] using hrun) hstep

end Matmul4x4.Proofs.PairedProducerCut
