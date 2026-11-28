import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.ExactProducts
namespace Matmul4x4.Proofs.ComponentCharge

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

open Matmul4x4.Proofs.CutwidthM1

def portSpace : XorMod (Nat → Bool) where
  zero := fun _ => false
  add x y := fun j => bxor (x j) (y j)
  add_zero x := by funext j; exact bxor_false _
  zero_add x := by funext j; exact false_bxor _
  add_comm x y := by funext j; exact bxor_comm _ _
  add_assoc x y z := by funext j; exact bxor_assoc _ _ _
  add_self x := by funext j; exact bxor_self _

/-- A forward certificate for a projected suffix. The multiplication clause
    is local to each actual read-before-write step. Its seeds can therefore
    include recomputed products. -/
def MulPorts (project : Poly → Nat → Bool) (seeds : List (Nat → Bool)) :=
  fun i (_m next : Mem) =>
    isMulInst i = true → ∀ v, memGet next (instDst i) = some v →
      InSpan portSpace seeds (project v)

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

/-- Every read operand and final output in the suffix has a joint linear and
    quadratic representation from the same cut cells and the product seeds. -/
theorem replay_ports (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds gs : List (Nat → Bool)) (hseed : seeds ⊆ gs)
    (post : List Inst) (outs : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂)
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
        intro pre j rest m₁ m₂ c₁ c₂ he hrun hstep
        exact hgate (i :: pre) j rest m₁ m₂ c₁ c₂ (by simp [he])
          (by simpa only [runOps, hs] using hrun) hstep) (by
        intro a ha v hv
        by_cases he : a = instDst i
        · subst a
          exact step_project project hadd hsub seeds gs hseed hs
            (hgate [] i tail m next c cn rfl rfl hs) hsrc hv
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

/-- A suffix with a certificate for n independent projected ports and at
    most k new seed vectors requires n-k live cells at the cut. -/
theorem certified_suffix_reads (p : Program) (post : List Inst) (S n : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂)
    (witnesses : List (Nat → Bool)) (hlen : witnesses.length = n)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero witnesses i j = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
       (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
       (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
       ∀ w ∈ witnesses, InSpan portSpace gs w) :
    n - (S + seeds.length) ≤ countGt S (allSrcs post) + exitReadsAbove S p := by
  let gs := (liveTau post p.outputs).map (fun a => project ((memGet m a).getD [])) ++ seeds
  obtain ⟨hfinal, hreads⟩ := replay_ports project hadd hsub seeds gs
    (fun _ h => List.mem_append_right _ h) post p.outputs hr hgate (by
      intro a ha v hv
      apply inSpan_mem portSpace gs
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr ha, by simp [hv]⟩)
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert gs hfinal hreads)
  have hcharge := suffix_exit_reads_ge S p post hr hout
  simp only [hlen, gs, List.length_append, List.length_map] at hdim
  omega


private def aCoord (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
private def bCoord (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem columnA_eval :
    ∀ i k j t : Fin 4, ∀ x : Fin 32,
      cOut i j (bCoord k t) x = (if j = t then unitVec (aCoord i k) x else false) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem columnB_eval :
    ∀ k j i t : Fin 4, ∀ x : Fin 32,
      cOut i j (aCoord t k) x = (if i = t then unitVec (bCoord k j) x else false) := by
  decide

/-- Every nonzero linear functional sees four independent output
    contractions, with a row or column chosen by one of its nonzero units. -/
theorem four_contracted_outputs (dual : LinVec → Bool) (hz : dual vZero = false)
    (hne : ∃ x : Fin 32, dual (unitVec x) = true) :
    ∃ (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32),
      ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t) := by
  obtain ⟨x, hx⟩ := hne
  by_cases hA : x.val < 16
  · let i : Fin 4 := ⟨x.val / 4, by omega⟩
    let k : Fin 4 := ⟨x.val % 4, by omega⟩
    have he : aCoord i k = x := by apply Fin.ext; simp [aCoord, i, k]; omega
    refine ⟨fun _ => i, id, bCoord k, ?_⟩
    intro j t
    by_cases h : j = t
    · have hvec : iota (cOut i j) (bCoord k t) = unitVec x := by
        funext r
        simpa [iota, h, he] using columnA_eval i k j t r
      simp only [id]; rw [hvec, hx]; simp [h]
    · have hvec : iota (cOut i j) (bCoord k t) = vZero := by
        funext r
        simpa [iota, h, vZero] using columnA_eval i k j t r
      simp [h, hvec, hz]
  · let k : Fin 4 := ⟨(x.val - 16) / 4, by omega⟩
    let j : Fin 4 := ⟨(x.val - 16) % 4, by omega⟩
    have he : bCoord k j = x := by apply Fin.ext; simp [bCoord, j, k]; omega
    refine ⟨id, fun _ => j, fun t => aCoord t k, ?_⟩
    intro i t
    by_cases h : i = t
    · have hvec : iota (cOut i j) (aCoord t k) = unitVec x := by
        funext r
        simpa [iota, h, he] using columnB_eval k j i t r
      simp only [id]; rw [hvec, hx]; simp [h]
    · have hvec : iota (cOut i j) (aCoord t k) = vZero := by
        funext r
        simpa [iota, h, vZero] using columnB_eval k j i t r
      simp [h, hvec, hz]

/-- Test the 32 linear coordinates and four selected contractions of each
    quadratic component. For mixed intermediates both tests use the same
    cell and hence the same coefficient in a span representation. -/
def rankLossProjection (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (v : Poly) (j : Nat) : Bool :=
  if h : j < 32 then lOfPoly v ⟨j,h⟩
  else if k : j - 32 < 4 then dual (iota (qOfPoly v) (coord ⟨j - 32,k⟩))
  else false

theorem rankLossProjection_add (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    rankLossProjection dual coord (polyAdd x y) =
      portSpace.add (rankLossProjection dual coord x) (rankLossProjection dual coord y) := by
  funext j
  change rankLossProjection dual coord (polyAdd x y) j =
    bxor (rankLossProjection dual coord x j) (rankLossProjection dual coord y j)
  unfold rankLossProjection
  split
  · simp [lOfPoly_polyAdd, vAdd]
  · split
    · rw [qOfPoly_polyAdd, ← hd]
      rfl
    · rfl

theorem rankLossProjection_sub (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    rankLossProjection dual coord (polySub x y) =
      portSpace.add (rankLossProjection dual coord x) (rankLossProjection dual coord y) := by
  funext j
  change rankLossProjection dual coord (polySub x y) j =
    bxor (rankLossProjection dual coord x j) (rankLossProjection dual coord y j)
  unfold rankLossProjection
  split
  · simp [lOfPoly_polySub, vAdd]
  · split
    · rw [qOfPoly_polySub, ← hd]
      rfl
    · rfl


open Matmul4x4.Proofs.LoomisWhitney

private noncomputable def productSources (i : Inst) (m next : Mem) : List LinVec :=
  match i with
  | .mul d s t =>
    match memGet m s, memGet m t, memGet next d with
    | some u, some v, some w =>
      if qOfPoly w = qZero then [] else [lOfPoly u, lOfPoly v]
    | _, _, _ => []
  | _ => []

private noncomputable def operands (ops : List Inst) (m : Mem) : List LinVec :=
  match ops with
  | [] => []
  | i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) => productSources i m next ++ operands rest next

private theorem exact_subset_operands (ops : List Inst) (m : Mem) (out : List Nat) :
    ∀ uv ∈ collectEssMulWedgesExact m ops out, uv.1 ∈ operands ops m ∧ uv.2 ∈ operands ops m := by
  induction ops generalizing m with
  | nil => simp [collectEssMulWedgesExact]
  | cons i rest ih =>
    simp only [collectEssMulWedgesExact, operands]
    cases hs : stepInst m 0 i with
    | none => simp
    | some state =>
      obtain ⟨next, cost⟩ := state
      have tail (uv : LinVec × LinVec) (h : uv ∈ collectEssMulWedgesExact next rest out) :
          uv.1 ∈ productSources i m next ++ operands rest next ∧
          uv.2 ∈ productSources i m next ++ operands rest next := by
        have ht := ih next uv h
        exact ⟨List.mem_append_right _ ht.1, List.mem_append_right _ ht.2⟩
      cases i with
      | copy | add | sub => simpa [productSources] using ih next
      | mul d s t =>
        cases h₁ : memGet m s <;> cases h₂ : memGet m t <;> cases h₃ : memGet next d
        all_goals simp only [h₁, h₂, h₃]
        all_goals try exact tail
        rename_i u v w
        by_cases he : d ∈ qLiveExactBefore next rest out ∧ qOfPoly w ≠ qZero
        · simp only [decide_eq_true he, ite_true]
          intro uv huv
          rcases List.mem_cons.mp huv with rfl | h
          · simp [productSources, h₁, h₂, h₃, he.2]
          · exact tail _ h
        · simp only [decide_eq_false he, Bool.false_eq_true, ite_false]
          exact tail

private theorem columns_in_operands {gs : List LinVec} {ws : List (LinVec × LinVec)} {q : QuadForm}
    (hws : ∀ w ∈ ws, w.1 ∈ gs ∧ w.2 ∈ gs)
    (hq : InSpan quadXorMod (ws.map fun w => wedge w.1 w.2) q) : ImInSpan gs q := by
  obtain ⟨mask, hmask, rfl⟩ := hq
  intro j
  induction ws generalizing mask with
  | nil => exact inSpan_zero linXorMod _
  | cons w ws ih =>
    have htail := ih (fun v hv => hws v (List.Mem.tail _ hv)) (mask / 2) (by
      simp only [List.map_cons, List.length_cons, pow2_succ] at hmask
      omega)
    simp only [List.map_cons, comb]
    split
    · change InSpan linXorMod gs (vAdd (iota (wedge w.1 w.2) j) _)
      apply inSpan_add linXorMod _ _ htail
      rw [iota_wedge]
      have hw := hws w (List.Mem.head _)
      exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ hw.2))
        (inSpan_vScale _ _ (inSpan_mem linXorMod _ hw.1))
    · exact htail

private def Full (gs : List LinVec) := ∀ v, InSpan linXorMod gs v

private theorem full_from_units {gs : List LinVec}
    (hs : ∀ j, InSpan linXorMod gs (unitVec j)) : Full gs := by
  intro v
  classical
  have hbuild (n : Nat) (hn : n ≤ 32) :
      InSpan linXorMod gs (fun j => if j.val < n then v j else false) := by
    induction n with
    | zero =>
      have he : (fun j : Fin 32 => if j.val < 0 then v j else false) = vZero := by
        funext j
        simp [vZero]
      rw [he]
      exact inSpan_zero linXorMod gs
    | succ n ih =>
      have hip := ih (by omega)
      let j : Fin 32 := ⟨n, by omega⟩
      have he : (fun k : Fin 32 => if k.val < n + 1 then v k else false) =
          vAdd (vScale (v j) (unitVec j)) (fun k => if k.val < n then v k else false) := by
        funext k
        by_cases hk : k = j
        · subst k
          simp [j, vAdd, vScale, unitVec, bxor_false]
        · have hne : k.val ≠ n := fun h => hk (Fin.ext h)
          have he : (k.val < n + 1) = (k.val < n) := propext (by omega)
          simp [vAdd, vScale, unitVec, show (k == j) = false by simp [hk], he, false_bxor]
      rw [he]
      exact inSpan_add linXorMod gs (inSpan_vScale gs _ (hs j)) hip
  simpa using hbuild 32 (by decide)

private theorem full_initial (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    Full (operands p.ops (List.zip p.inputs (symbolicInputs 4))) := by
  apply full_from_units
  intro x
  by_cases hA : x.val < 16
  · let i : Fin 4 := ⟨x.val / 4, by omega⟩
    let k : Fin 4 := ⟨x.val % 4, by omega⟩
    have he : aCoord i k = x := by apply Fin.ext; simp [aCoord, i, k]; omega
    have hh := columns_in_operands (exact_subset_operands p.ops _ p.outputs)
      (Matmul4x4.Proofs.ExactProducts.spans_outputs p hr hc i 0) (bCoord k 0)
    have hcol : iota (cOut i 0) (bCoord k 0) = unitVec x := by
      funext y
      simpa [iota, he] using (columnA_eval i k 0 0 y)
    rwa [hcol] at hh
  · let k : Fin 4 := ⟨(x.val - 16) / 4, by omega⟩
    let j : Fin 4 := ⟨(x.val - 16) % 4, by omega⟩
    have he : bCoord k j = x := by apply Fin.ext; simp [bCoord, k, j]; omega
    have hh := columns_in_operands (exact_subset_operands p.ops _ p.outputs)
      (Matmul4x4.Proofs.ExactProducts.spans_outputs p hr hc 0 j) (aCoord 0 k)
    have hcol : iota (cOut 0 j) (aCoord 0 k) = unitVec x := by
      funext y
      simpa [iota, he] using (columnB_eval k j 0 0 y)
    rwa [hcol] at hh

private theorem span_cons (x v : LinVec) (gs : List LinVec) :
    InSpan linXorMod (x :: gs) v ↔
      InSpan linXorMod gs v ∨ InSpan linXorMod gs (vAdd x v) := by
  have cancel (y : LinVec) : vAdd x (vAdd x y) = y := by
    change linXorMod.add x (linXorMod.add x y) = y
    rw [← linXorMod.add_assoc, linXorMod.add_self, linXorMod.zero_add]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simp only [List.length_cons, pow2_succ] at hn
    have htail : InSpan linXorMod gs (comb linXorMod gs (n / 2)) := ⟨n/2, by omega, rfl⟩
    simp only [comb]
    split
    · exact Or.inr (by rw [show linXorMod.add = vAdd from rfl, cancel]; exact htail)
    · exact Or.inl htail
  · intro h
    have lift {y : LinVec} (hy : InSpan linXorMod gs y) : InSpan linXorMod (x :: gs) y :=
      inSpan_mono linXorMod gs (fun _ hm => inSpan_mem linXorMod _ (List.Mem.tail _ hm)) hy
    rcases h with h | h
    · exact lift h
    · have ha := inSpan_add linXorMod (x :: gs)
        (inSpan_mem linXorMod (x :: gs) (List.Mem.head gs)) (lift h)
      change InSpan linXorMod (x :: gs) (vAdd x (vAdd x v)) at ha
      rwa [cancel] at ha

private theorem one_step_dual (head tail : List LinVec) (hsize : head.length ≤ 2)
    (hfull : Full (head ++ tail)) (hproper : ¬ Full tail) :
    ∃ dual : LinVec → Bool, dual vZero = false ∧
      (∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) ∧
      (∀ x ∈ tail, dual x = false) ∧ (∃ j, dual (unitVec j) = true) := by
  classical
  have hsep : ∃ x gs, Full (x :: gs) ∧ ¬ Full gs ∧ tail ⊆ gs := by
    cases head with
    | nil => exact False.elim (hproper hfull)
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, tail, hfull, hproper, fun _ h => h⟩
      | cons y ys =>
        have he : ys = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hsize; omega)
        subst ys
        by_cases hy : Full (y :: tail)
        · exact ⟨y, tail, hy, hproper, fun _ h => h⟩
        · exact ⟨x, y :: tail, hfull, hy, fun _ h => List.Mem.tail _ h⟩
  obtain ⟨x, gs, hf, hp, hsub⟩ := hsep
  let dual : LinVec → Bool := fun v => decide (¬ InSpan linXorMod gs v)
  have hx : ¬ InSpan linXorMod gs x := by
    intro hx
    apply hp
    intro v
    exact inSpan_mono linXorMod (x :: gs) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact inSpan_mem linXorMod gs hy) (hf v)
  have hcoset (v : LinVec) (hv : ¬ InSpan linXorMod gs v) :
      InSpan linXorMod gs (vAdd x v) := ((span_cons x v gs).mp (hf v)).resolve_left hv
  have hxor (u v : LinVec) (hu : InSpan linXorMod gs u) (hv : InSpan linXorMod gs v) :
      InSpan linXorMod gs (vAdd u v) := inSpan_add linXorMod gs hu hv
  refine ⟨dual, by simp [dual, show InSpan linXorMod gs vZero from inSpan_zero linXorMod gs], ?_,
    fun v hv => by simp [dual, inSpan_mem linXorMod gs (hsub hv)], ?_⟩
  · intro u v
    have huCancel : vAdd u (vAdd u v) = v := by
      change linXorMod.add u (linXorMod.add u v) = v
      rw [← linXorMod.add_assoc, linXorMod.add_self, linXorMod.zero_add]
    have hvCancel : vAdd v (vAdd u v) = u := by
      change linXorMod.add v (linXorMod.add u v) = u
      rw [linXorMod.add_comm u v, ← linXorMod.add_assoc, linXorMod.add_self, linXorMod.zero_add]
    by_cases hu : InSpan linXorMod gs u <;> by_cases hv : InSpan linXorMod gs v
    · simp [dual, bxor, hu, hv, hxor u v hu hv]
    · have hn : ¬ InSpan linXorMod gs (vAdd u v) := fun h =>
        hv (huCancel ▸ hxor u _ hu h)
      simp [dual, bxor, hu, hv, hn]
    · have hn : ¬ InSpan linXorMod gs (vAdd u v) := fun h =>
        hu (hvCancel ▸ hxor v _ hv h)
      simp [dual, bxor, hu, hv, hn]
    · have he : vAdd (vAdd x u) (vAdd x v) = vAdd u v := by
        funext j
        simp only [vAdd]
        cases x j <;> cases u j <;> cases v j <;> rfl
      have hh := he ▸ hxor _ _ (hcoset u hu) (hcoset v hv)
      simp [dual, bxor, hu, hv, hh]
  · apply Classical.byContradiction
    intro h
    apply hp
    apply full_from_units
    intro j
    apply Classical.byContradiction
    intro hj
    exact h ⟨j, by simp [dual, hj]⟩

private theorem critical_boundary (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hfull : Full (operands ops m)) :
    ∃ pre i rest before after cb ca, ops = pre ++ i :: rest ∧
      runOps m c pre = some (before, cb) ∧ stepInst before cb i = some (after, ca) ∧
      runOps after ca rest = some (f, cf) ∧ Full (operands (i :: rest) before) ∧
      ¬ Full (operands rest after) := by
  classical
  induction ops generalizing m c with
  | nil =>
    exfalso
    obtain ⟨n, _, h⟩ := hfull (unitVec 0)
    have hh := congrFun h 0
    simp [operands, comb, linXorMod, vZero, unitVec] at hh
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hs] at hr
      by_cases hnext : Full (operands rest next)
      · obtain ⟨pre, j, tail, before, after, cb, ca, ho, hp, hj, ht, hf, hnf⟩ := ih hr hnext
        exact ⟨i :: pre, j, tail, before, after, cb, ca, by simp [ho],
          by simpa [runOps, hs] using hp, hj, ht, hf, hnf⟩
      · exact ⟨[], i, rest, m, next, c, cn, rfl, rfl, hs, hr, hfull, hnext⟩

private theorem operand_occurrence (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v) {x : LinVec}
    (hx : x ∈ operands ops m) :
    ∃ pre i rest before cb a v, ops = pre ++ i :: rest ∧
      runOps m c pre = some (before,cb) ∧ a ∈ instSrcs i ∧
      memGet before a = some v ∧ lOfPoly v = x ∧ qOfPoly v = qZero := by
  induction ops generalizing m c with
  | nil => simp [operands] at hx
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [operands, hs0] at hx
      rcases List.mem_append.mp hx with h | h
      · cases i with
        | copy | add | sub => simp [productSources] at h
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,hm⟩ := stepInst_mul_inv hs
          simp only [productSources, hu, hv, hm, memGet_memSet_eq] at h
          split at h
          · simp at h
          · rename_i hn
            have hpure := (polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw).2.2.2 hn
            rcases (show x = lOfPoly u ∨ x = lOfPoly v by simpa using h) with rfl | rfl
            · exact ⟨[], .mul d s t, rest, m, c, s, u, rfl, rfl, by simp [instSrcs], hu, rfl, hpure.1⟩
            · exact ⟨[], .mul d s t, rest, m, c, t, v, rfl, rfl, by simp [instSrcs], hv, rfl, hpure.2⟩
      · obtain ⟨pre, j, tail, before, cb, a, v, he, hp, hsrc, hv, hl, hq⟩ :=
          ih hr (stepInst_preserves_validDeg hd hs) h
        exact ⟨i :: pre, j, tail, before, cb, a, v, by simp [he],
          by simpa [runOps, hs] using hp, hsrc, hv, hl, hq⟩

private theorem occurrence_operands (pre : List Inst) (i : Inst) (rest : List Inst)
    {m before after : Mem} {c cb ca : Nat}
    (hp : runOps m c pre = some (before,cb))
    (hi : stepInst before cb i = some (after,ca)) :
    ∀ x ∈ productSources i before after, x ∈ operands (pre ++ i :: rest) m := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨_, hs0⟩ := stepInst_zero_of_some hi
    simp only [List.nil_append, operands, hs0]
    exact fun _ hx => List.mem_append_left _ hx
  | cons j pre ih =>
    simp only [runOps] at hp
    cases hj : stepInst m c j with
    | none => simp [hj] at hp
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hj] at hp
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hj
      intro x hx
      simp only [List.cons_append, operands, hs0]
      exact List.mem_append_right _ (ih hp x hx)

private theorem projection_tail_mul (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false)
    (ha : ∀ u v, dual (vAdd u v) = bxor (dual u) (dual v))
    (ops : List Inst) {m before after : Mem} {c cb ca : Nat}
    (hdual : ∀ x ∈ operands ops m, dual x = false)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (pre : List Inst) (i : Inst) (rest : List Inst)
    (he : ops = pre ++ i :: rest) (hp : runOps m c pre = some (before,cb))
    (hi : stepInst before cb i = some (after,ca)) :
    MulPorts (rankLossProjection dual coord) [] i before after := by
  intro hmul w hw
  have hd' := runOps_preserves_validDeg pre hp hd
  cases i with
  | add | sub | copy => cases hmul
  | mul d s t =>
    obtain ⟨u,v,w',hu,hv,hp',hm⟩ := stepInst_mul_inv hi
    simp only [instDst, hm, memGet_memSet_eq, Option.some.injEq] at hw
    subst w'
    obtain ⟨_, hl, hq, _⟩ := polyMulChecked_props (hd' _ _ hu) (hd' _ _ hv) hp'
    have hzero : rankLossProjection dual coord w = portSpace.zero := by
      funext j
      by_cases hn : qOfPoly w = qZero
      · simp [rankLossProjection, hl, vZero, hn, show ∀ r, iota qZero r = vZero from fun _ => rfl, hz, portSpace]
      · have hmemb : ∀ x ∈ productSources (.mul d s t) before after, dual x = false := by
          intro x hx
          apply hdual x
          rw [he]
          exact occurrence_operands pre (.mul d s t) rest hp hi x hx
        have hu0 := hmemb (lOfPoly u) (by simp [productSources, hu, hv, hm, memGet_memSet_eq, hn])
        have hv0 := hmemb (lOfPoly v) (by simp [productSources, hu, hv, hm, memGet_memSet_eq, hn])
        unfold rankLossProjection
        split
        · simp [hl, vZero, portSpace]
        · split
          · rw [hq, iota_wedge, ha]
            cases lOfPoly u (coord _) <;> cases lOfPoly v (coord _) <;>
              simp [show ∀ x, vScale false x = vZero from fun _ => rfl,
                show ∀ x, vScale true x = x from fun x => funext fun k => by simp [vScale],
                hu0, hv0, hz, portSpace, bxor]
          · rfl
    rw [hzero]
    exact inSpan_zero portSpace []

private def linearPort (v : LinVec) (j : Nat) : Bool :=
  if h : j < 32 then v ⟨j,h⟩ else false

private theorem span_linearPort (gs : List (Nat → Bool)) (xs : List LinVec)
    (hx : ∀ x ∈ xs, InSpan portSpace gs (linearPort x))
    {v : LinVec} (hv : InSpan linXorMod xs v) :
    InSpan portSpace gs (linearPort v) := by
  obtain ⟨n, hn, rfl⟩ := hv
  induction xs generalizing n with
  | nil =>
    have he : linearPort vZero = portSpace.zero := by funext j; simp [linearPort, vZero, portSpace]
    rw [show comb linXorMod [] n = vZero from rfl, he]
    exact inSpan_zero portSpace gs
  | cons x xs ih =>
    have ht := ih (fun y hy => hx y (List.Mem.tail _ hy)) (n / 2) (by
      simp only [List.length_cons, pow2_succ] at hn
      omega)
    simp only [comb]
    split
    · have he (u w : LinVec) :
          linearPort (linXorMod.add u w) = portSpace.add (linearPort u) (linearPort w) := by
        funext j
        by_cases hj : j < 32 <;> simp [linearPort, hj, portSpace, linXorMod, vAdd, bxor]
      rw [he]
      exact inSpan_add portSpace gs (hx x (List.Mem.head _)) ht
    · exact ht

private def unitPort (i j : Nat) : Bool := i == j

private theorem linearPort_unit (i : Fin 32) : linearPort (unitVec i) = unitPort i.val := by
  funext j
  by_cases h : j < 32
  · change (if hj : j < 32 then (⟨j,hj⟩ : Fin 32) == i else false) = (i.val == j)
    rw [dite_eq_left h]
    by_cases hj : j = i.val
    · have he : (⟨j,h⟩ : Fin 32) = i := Fin.ext hj
      simp [hj]
    · have he : (⟨j,h⟩ : Fin 32) ≠ i := fun e => hj (congrArg Fin.val e)
      rw [beq_false_of_ne' he, beq_false_of_ne' (Ne.symm hj)]
  · have hn : i.val ≠ j := by have := i.isLt; omega
    simp [linearPort, unitPort, h, hn]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero : ∀ i j : Fin 4, ∀ x : Fin 32,
    lOfPoly (nthDef [] (expectedMatmulOutputs 4) (4*i.val+j.val)) x = false := by
  decide

private theorem projected_output (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hq : ∀ j t, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (gs : List (Nat → Bool))
    (hout : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v)) (j : Fin 4) :
    InSpan portSpace gs (unitPort (32 + j.val)) := by
  obtain ⟨hlen, _, hm⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  let idx := 4 * (row j).val + (col j).val
  have hi : idx < p.outputs.length := by have := (row j).isLt; have := (col j).isLt; omega
  have hh := hout _ (nthDef_mem 0 p.outputs idx hi) _ (hm idx hi)
  have he : rankLossProjection dual coord (nthDef [] (expectedMatmulOutputs 4) idx) =
      unitPort (32 + j.val) := by
    funext t
    unfold rankLossProjection
    split
    · rename_i ht
      rw [expected_linear_zero (row j) (col j)]
      simp [unitPort, show 32+j.val ≠ t by omega]
    · rename_i ht
      split
      · rename_i h4
        rw [qOfPoly_expected, hq]
        by_cases he : j.val = t - 32
        · have hfin : j = (⟨t-32,h4⟩ : Fin 4) := Fin.ext he
          simp [hfin, unitPort, show 32+(t-32)=t by omega]
        · have hfin : j ≠ (⟨t-32,h4⟩ : Fin 4) := fun h => he (congrArg Fin.val h)
          rw [unitPort, beq_false_of_ne' hfin, beq_false_of_ne' (show 32+j.val ≠ t by omega)]
      · rename_i h4
        have hj := j.isLt
        simp [unitPort, show 32+j.val ≠ t by omega]
  rwa [he] at hh

set_option maxHeartbeats 2000000 in
theorem tier25_ge_ten (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    10 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p := by
  obtain ⟨pre, i, rest, before, after, cb, ca, hops, hpre, hi, ht, hf, hproper⟩ :=
    critical_boundary p.ops hr (full_initial p hr hc)
  obtain ⟨_, hi0⟩ := stepInst_zero_of_some hi
  have hh : Full (productSources i before after ++ operands rest after) := by
    simpa only [operands, hi0] using hf
  have hsize : (productSources i before after).length ≤ 2 := by
    cases i with
    | copy | add | sub => simp [productSources]
    | mul d s t =>
      cases hs : memGet before s <;> cases ht' : memGet before t <;> cases hd' : memGet after d
      all_goals simp only [productSources, hs, ht', hd']
      all_goals first | decide | (split <;> simp)
  obtain ⟨dual, hz, ha, hd, hnonzero⟩ := one_step_dual _ _ hsize hh hproper
  obtain ⟨row, col, coord, hq⟩ := four_contracted_outputs dual hz hnonzero
  let pr := rankLossProjection dual coord
  let crit := pr ((memGet after (instDst i)).getD [])
  have hbefore := runOps_preserves_validDeg pre hpre
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
  have hafter := stepInst_preserves_validDeg hbefore hi
  have hsuffix : runOps before cb (i :: rest) = some (f,cf) := by simpa only [runOps, hi] using ht
  obtain ⟨_, hpos, _⟩ := collectOutputs_props p.outputs hc
  let witnesses := (finList 36).map (fun i => unitPort i.val)
  have hbound := certified_suffix_reads p (i :: rest) 25 36 pr
    (rankLossProjection_add dual coord ha) (rankLossProjection_sub dual coord ha)
    [crit] hsuffix hpos ?_ witnesses (by simp [witnesses, length_finList]) ?_ ?_
  · unfold opsReadsAbove
    rw [sumList_ops_eq_countGt_allSrcs, hops, allSrcs_append, countGt_append]
    simp only [List.length_cons, List.length_nil] at hbound
    omega
  · intro pre' j tail m₁ m₂ c₁ c₂ he hp hj
    cases pre' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      rw [hi] at hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl,rfl⟩ := hj
      intro _ v hv
      apply inSpan_mem portSpace [crit]
      simp [crit,hv]
    | cons k pre' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      simp only [runOps,hi] at hp
      have h := projection_tail_mul dual coord hz ha rest hd hafter pre' j tail he hp hj
      intro hj' v hv
      exact inSpan_mono portSpace [] (by simp) (h hj' v hv)
  · intro a b ha' _
    have hget : nthDef portSpace.zero witnesses a = unitPort a := by
      exact nthDef_finList_map portSpace.zero (fun i => unitPort i.val) ⟨a, ha'⟩
    rw [hget]
    rfl
  · intro gs ho hs w hw
    obtain ⟨⟨j,hj36⟩, _, rfl⟩ := List.mem_map.mp hw
    change InSpan portSpace gs (unitPort j)
    by_cases hj32 : j < 32
    · have hpure : ∀ x ∈ operands (i :: rest) before, InSpan portSpace gs (linearPort x) := by
        intro x hx
        obtain ⟨pre',inst,tail,mem,cst,a,v,he,hp,ha',hv,hl,hz'⟩ :=
          operand_occurrence (i :: rest) hsuffix hbefore hx
        have hh := hs pre' inst tail mem cst a v he hp ha' hv
        have hpv : pr v = linearPort x := by
          funext t
          simp [pr, rankLossProjection, linearPort, hl, hz',
            show ∀ r, iota qZero r = vZero from fun _ => rfl, hz]
        rwa [hpv] at hh
      have hl := span_linearPort gs _ hpure (hf (unitVec ⟨j,hj32⟩))
      rwa [linearPort_unit] at hl
    · have he : 32 + (j - 32) = j := by omega
      let k : Fin 4 := ⟨j - 32, by omega⟩
      have h := projected_output p hc dual row col coord hq gs ho k
      change InSpan portSpace gs (unitPort (32 + (j - 32))) at h
      rwa [he] at h

end Matmul4x4.Proofs.ComponentCharge
