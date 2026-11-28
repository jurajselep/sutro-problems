import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.DependencyPaths

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical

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
theorem replay_ports_live (project : Poly → Nat → Bool)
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
  apply replay_ports_live project hadd hsub seeds gs hseed post outs hr _ hstart
  intro pre i rest m₁ m₂ c₁ c₂ split run step _
  exact hgate pre i rest m₁ m₂ c₁ c₂ split run step

/-- A suffix with a certificate for n independent projected ports and at
    most k new seed vectors requires n-k live cells at the cut. -/
theorem certified_suffix_live_gated (p : Program) (post : List Inst) (n : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → instDst i ∈ liveAt rest p.outputs →
      MulPorts project seeds i m₁ m₂)
    (witnesses : List (Nat → Bool)) (hlen : witnesses.length = n)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero witnesses i j = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
       (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
       (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
       ∀ w ∈ witnesses, InSpan portSpace gs w) :
    n ≤ (liveTau post p.outputs).length + seeds.length := by
  let gs := (liveTau post p.outputs).map (fun a => project ((memGet m a).getD [])) ++ seeds
  obtain ⟨hfinal, hreads⟩ := replay_ports_live project hadd hsub seeds gs
    (fun _ h => List.mem_append_right _ h) post p.outputs hr hgate (by
      intro a ha v hv
      apply inSpan_mem portSpace gs
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr ha, by simp [hv]⟩)
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert gs hfinal hreads)
  simp only [hlen, gs, List.length_append, List.length_map] at hdim
  omega

theorem certified_suffix_live (p : Program) (post : List Inst) (n : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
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
    n ≤ (liveTau post p.outputs).length + seeds.length := by
  apply certified_suffix_live_gated p post n project hadd hsub seeds hr _ witnesses hlen hpiv hcert
  intro pre i rest m₁ m₂ c₁ c₂ split run step _
  exact hgate pre i rest m₁ m₂ c₁ c₂ split run step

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
  have hdim := certified_suffix_live p post n project hadd hsub seeds hr
    hgate witnesses hlen hpiv hcert
  have hcharge := suffix_exit_reads_ge S p post hr hout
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

end Matmul4x4.Proofs.DependencyPaths
