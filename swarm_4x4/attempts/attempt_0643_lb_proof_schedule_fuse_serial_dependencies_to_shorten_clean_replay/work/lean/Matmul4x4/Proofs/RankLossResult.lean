import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.FourUse
import Matmul4x4.Proofs.LoomisWhitney

section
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

end Matmul4x4.Proofs.DependencyPaths
end

section
namespace Matmul4x4.Proofs.RankLossPivots

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths

/-- Embed the 32 linear coordinates in the first 32 ports. -/
def linearPorts (v : LinVec) (j : Nat) : Bool :=
  if h : j < 32 then v ⟨j,h⟩ else false

private theorem linearPorts_zero : linearPorts vZero = portSpace.zero := by
  funext j
  simp [linearPorts, vZero, portSpace]

private theorem linearPorts_add (x y : LinVec) :
    linearPorts (vAdd x y) = portSpace.add (linearPorts x) (linearPorts y) := by
  funext j
  by_cases hj : j < 32 <;> simp [linearPorts, portSpace, vAdd, hj] <;> rfl

private theorem linearPorts_comb_span (gs : List (Nat → Bool)) (xs : List LinVec)
    (hread : ∀ v ∈ xs, InSpan portSpace gs (linearPorts v)) (mask : Nat) :
    InSpan portSpace gs (linearPorts (comb linXorMod xs mask)) := by
  induction xs generalizing mask with
  | nil => exact linearPorts_zero ▸ inSpan_zero portSpace gs
  | cons x tail ih =>
    have hr := ih (fun y hy => hread y (List.Mem.tail _ hy)) (mask / 2)
    simp only [comb]
    split
    · change InSpan portSpace gs (linearPorts (vAdd x _))
      rw [linearPorts_add]
      exact inSpan_add portSpace gs (hread x (List.Mem.head _)) hr
    · exact hr

private def portUnit (i : Fin 36) : Nat → Bool := fun j => i.val == j

def witnesses : List (Nat → Bool) := (finList 36).map portUnit

theorem witnesses_len : witnesses.length = 36 := by simp [witnesses, length_finList]

theorem witnesses_pivot (i j : Nat) (hi : i < 36) (_hj : j < 36) :
    nthDef portSpace.zero witnesses i j = (i == j) := by
  rw [show nthDef portSpace.zero witnesses i = portUnit ⟨i,hi⟩ from
    nthDef_finList_map portSpace.zero portUnit ⟨i,hi⟩]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero :
    ∀ (i j : Fin 4) (x : Fin 32), lOfPoly (nthDef [] (expectedMatmulOutputs 4)
      (4*i.val+j.val)) x = false := by decide

private theorem lower_unit (i : Fin 36) (hi : i.val < 32) :
    linearPorts (unitVec ⟨i.val,hi⟩) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp only [linearPorts, hj, dite_true, unitVec, portUnit]
    change (j == i.val) = (i.val == j)
    exact BEq.comm
  · simp [linearPorts, portUnit, hj, show i.val ≠ j by omega]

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

private theorem contraction_unit_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (coord : Fin 4 → Fin 32) (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (gs : List (Nat → Bool))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v))
    (i : Fin 36) (hi : 32 ≤ i.val) : InSpan portSpace gs (portUnit i) := by
  let t : Fin 4 := ⟨i.val-32, by omega⟩
  rw [← upper_unit dual coord row col hp i hi t rfl]
  let idx := 4*(row t).val + (col t).val
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  have hidx : idx < p.outputs.length := by
    change 4*(row t).val + (col t).val < p.outputs.length
    omega
  exact hfinal _ (nthDef_mem 0 p.outputs idx hidx) _ (hout idx hidx)

/-- The four selected outputs generate every vector supported on the
    contraction ports, regardless of its linear provenance. -/
theorem contraction_ports_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (coord : Fin 4 → Fin 32) (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (gs : List (Nat → Bool))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v))
    (v : Nat → Bool) (hv : ∀ j, j < 32 ∨ 36 ≤ j → v j = false) :
    InSpan portSpace gs v := by
  let delta (i : Fin 36) := if v i.val then portUnit i else portSpace.zero
  have member (i : Fin 36) (hi : 32 ≤ i.val) : InSpan portSpace gs (delta i) := by
    unfold delta
    split
    · exact contraction_unit_span p hc dual coord row col hp gs hfinal i hi
    · exact inSpan_zero _ _
  have point (i : Fin 36) (j : Nat) : delta i j = (v i.val && (i.val == j)) := by
    cases e : v i.val <;> simp [delta, portUnit, portSpace, e]
  have eq : v = portSpace.add (delta 32)
      (portSpace.add (delta 33) (portSpace.add (delta 34) (delta 35))) := by
    funext j
    change v j = bxor (delta 32 j) (bxor (delta 33 j) (bxor (delta 34 j) (delta 35 j)))
    simp only [point]
    change v j = bxor (v 32 && (32 == j)) (bxor (v 33 && (33 == j))
      (bxor (v 34 && (34 == j)) (v 35 && (35 == j))))
    by_cases h : j < 32 ∨ 36 ≤ j
    · rw [hv j h]
      have n32 : (32 : Nat) ≠ j := by omega
      have n33 : (33 : Nat) ≠ j := by omega
      have n34 : (34 : Nat) ≠ j := by omega
      have n35 : (35 : Nat) ≠ j := by omega
      simp [bxor_false, beq_false_of_ne' n32, beq_false_of_ne' n33,
        beq_false_of_ne' n34, beq_false_of_ne' n35]
    · have hj : j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
      rcases hj with rfl | rfl | rfl | rfl <;>
        simp [bxor_false, false_bxor]
  rw [eq]
  exact inSpan_add _ _ (member 32 (by decide)) (inSpan_add _ _ (member 33 (by decide))
    (inSpan_add _ _ (member 34 (by decide)) (member 35 (by decide))))

/-- The pure operand directions and four observed output contractions span the
    same list of 36 coordinate units for every choice of cut generators. -/
theorem witnesses_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (coord : Fin 4 → Fin 32) (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (ops : List LinVec) (hunits : ∀ i : Fin 32, InSpan linXorMod ops (unitVec i))
    (gs : List (Nat → Bool)) (hreads : ∀ v ∈ ops, InSpan portSpace gs (linearPorts v))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v)) :
    ∀ w ∈ witnesses, InSpan portSpace gs w := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  by_cases hi : i.val < 32
  · rw [← lower_unit i hi]
    obtain ⟨mask, _, hm⟩ := hunits ⟨i.val,hi⟩
    rw [← hm]
    exact linearPorts_comb_span gs ops hreads mask
  · exact contraction_unit_span p hc dual coord row col hp gs hfinal i (by omega)

end Matmul4x4.Proofs.RankLossPivots
end

section
namespace Matmul4x4.Proofs.SuffixTrace

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

noncomputable def stepPure (m : Mem) (i : Inst) : List LinVec := by
  classical
  exact (instSrcs i).filterMap fun a => do
    let v ← memGet m a
    if qOfPoly v = qZero then some (lOfPoly v) else none

noncomputable def pureReads (m : Mem) : List Inst → List LinVec
  | [] => []
  | i :: rest => match stepInst m 0 i with
    | none => []
    | some (next, _) => stepPure m i ++ pureReads next rest

theorem stepPure_mem {m : Mem} {i : Inst} {a : Nat} {v : Poly}
    (ha : a ∈ instSrcs i) (hv : memGet m a = some v) (hq : qOfPoly v = qZero) :
    lOfPoly v ∈ stepPure m i := by
  classical
  exact List.mem_filterMap.mpr ⟨a, ha, by simp [hv, hq]⟩

theorem stepPure_iff {m : Mem} {i : Inst} {u : LinVec} :
    u ∈ stepPure m i ↔ ∃ a v, a ∈ instSrcs i ∧ memGet m a = some v ∧
      qOfPoly v = qZero ∧ lOfPoly v = u := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp h
    cases hv : memGet m a with
    | none => simp [hv] at he
    | some v =>
      by_cases hq : qOfPoly v = qZero
      · exact ⟨a, v, ha, hv, hq, by simpa [hv, hq] using he⟩
      · simp [hv, hq] at he
  · rintro ⟨a, v, ha, hv, hq, rfl⟩
    exact stepPure_mem ha hv hq

theorem pureReads_cons {m next : Mem} {i : Inst} {c c' : Nat}
    (hs : stepInst m c i = some (next, c')) (rest : List Inst) :
    pureReads m (i :: rest) = stepPure m i ++ pureReads next rest := by
  obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
  simp [pureReads, hs0]

theorem read_mem (pre : List Inst) {m m₁ m₂ : Mem} {c c₁ c₂ : Nat} {i : Inst} (rest : List Inst)
    (hp : runOps m c pre = some (m₁,c₁)) (hs : stepInst m₁ c₁ i = some (m₂,c₂))
    {a : Nat} {v : Poly} (ha : a ∈ instSrcs i) (hv : memGet m₁ a = some v)
    (hq : qOfPoly v = qZero) : lOfPoly v ∈ pureReads m (pre ++ i :: rest) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [List.nil_append, pureReads_cons hs]
    exact List.mem_append_left _ (stepPure_mem ha hv hq)
  | cons h t ih =>
    unfold runOps at hp
    cases hstep : stepInst m c h with
    | none => simp [hstep] at hp
    | some state =>
      obtain ⟨m', c'⟩ := state
      simp only [hstep] at hp
      rw [List.cons_append, pureReads_cons hstep]
      exact List.mem_append_right _ (ih hp)

theorem reads_source {m f : Mem} {c cf : Nat} {post : List Inst}
    (hr : runOps m c post = some (f,cf)) {u : LinVec} (hu : u ∈ pureReads m post) :
    ∃ pre i rest m₁ c₁ a v, post = pre ++ i :: rest ∧ runOps m c pre = some (m₁,c₁) ∧
      a ∈ instSrcs i ∧ memGet m₁ a = some v ∧ qOfPoly v = qZero ∧ lOfPoly v = u := by
  induction post generalizing m c with
  | nil => simp [pureReads] at hu
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨m', c'⟩ := state
      simp only [hs] at hr
      rw [pureReads_cons hs] at hu
      rcases List.mem_append.mp hu with hh | ht
      · obtain ⟨a,v,ha,hv,hq,hl⟩ := stepPure_iff.mp hh
        exact ⟨[],i,tail,m,c,a,v,rfl,rfl,ha,hv,hq,hl⟩
      · obtain ⟨pre,k,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,hl⟩ := ih hr ht
        exact ⟨i::pre,k,rest,m₁,c₁,a,v,by simp [he],by simpa only [runOps,hs] using hp,ha,hv,hq,hl⟩

end Matmul4x4.Proofs.SuffixTrace
end

section
namespace Matmul4x4.Proofs.RankLossBoundary

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.SuffixTrace

private theorem hit_witness (a : Nat) (written : List Nat) (ss : List Nat)
    (h : 0 < unwAddrHits a written ss) : a ∈ ss ∧ a ∉ written := by
  induction ss with
  | nil => simp [unwAddrHits, sumList] at h
  | cons s ss ih =>
    by_cases hit : s = a ∧ a ∉ written
    · exact ⟨List.mem_cons.mpr (Or.inl hit.1.symm), hit.2⟩
    · have htail : 0 < unwAddrHits a written ss := by
        simpa [unwAddrHits, sumList, hit, b2n] using h
      obtain ⟨hin,hn⟩ := ih htail
      exact ⟨List.Mem.tail _ hin,hn⟩

private theorem pure_mem_of_unwritten (a : Nat) (v : Poly) (hq : isQZero v)
    (ops : List Inst) {m f : Mem} {c cf : Nat} (written : List Nat)
    (hr : runOps m c ops = some (f,cf))
    (hm : a ∉ written → memGet m a = some v)
    (hh : 0 < traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops) :
    lOfPoly v ∈ pureReads m ops := by
  induction ops generalizing m c written with
  | nil => simp [traceUnwNonMulHits, traceUnwMulHits] at hh
  | cons i rest ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨m',c'⟩
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      rw [pureReads_cons hs rest]
      by_cases hit : 0 < unwAddrHits a written (instSrcs i)
      · obtain ⟨hin,hn⟩ := hit_witness _ _ _ hit
        apply List.mem_append_left
        exact stepPure_mem hin (hm hn) hq
      · have hz : unwAddrHits a written (instSrcs i) = 0 := by omega
        simp only [traceUnwNonMulHits, traceUnwMulHits, hs0, hz, ite_self, Nat.zero_add] at hh
        apply List.mem_append_right
        apply ih (instDst i :: written) hr _ hh
        intro hn
        have hne : a ≠ instDst i := fun e => hn (by simp [e])
        rw [stepInst_other_eq hs hne]; exact hm (fun h => hn (List.Mem.tail _ h))

/-- Every original unit occurs as the linear part of an instruction source before
    the input's first overwrite. -/
theorem full_trace (p : Program) (hv : ValidMatmul4x4 p) (u : Fin 32) :
    unitVec u ∈ pureReads (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨hlen,_,hnd,f,cf,hr,hcol⟩ := unpack_valid p hv
  let a := nthDef 0 p.inputs u.val
  let m := List.zip p.inputs (symbolicInputs 4)
  have hn : u.val < p.inputs.length := by rw [hlen]; exact u.isLt
  have heqlen : p.inputs.length = (symbolicInputs 4).length := by
    rw [hlen]; rfl
  obtain ⟨v,hm⟩ := memGet_zip_of_mem_keys (vs := symbolicInputs 4) heqlen (nthDef_mem 0 p.inputs u.val hn)
  have hq := (initMem_validDeg_and_qZero p.inputs _ v hm).2
  obtain ⟨j,hj,haddr,hval⟩ := memGet_zip_index heqlen hm
  have heq := nthDef_inj_of_noDup 0 p.inputs hnd j u.val hj hn haddr
  subst j
  have hlin : lOfPoly v = unitVec u := by
    funext k; rw [← hval, lOfPoly_symbolicInputs4 u.isLt k]
    change (u.val == k.val) = (k.val == u.val); exact BEq.comm
  have hf := unw_input_4read p hlen hr hcol u
  change 4 ≤ 4 * traceUnwNonMulHits a m [] p.ops + traceUnwMulHits a m [] p.ops at hf
  rw [← hlin]; apply pure_mem_of_unwritten a v hq p.ops [] hr (fun _ => hm)
  change 0 < traceUnwNonMulHits a m [] p.ops + traceUnwMulHits a m [] p.ops
  omega

private theorem locate (ops : List Inst) {initial f : Mem} {cost cf : Nat}
    (hr : runOps initial cost ops = some (f,cf))
    (hf : ∀ u, InSpan linXorMod (pureReads initial ops) (unitVec u)) :
    ∃ pre i rest before c after c', ops = pre ++ i :: rest ∧
      runOps initial cost pre = some (before,c) ∧ stepInst before c i = some (after,c') ∧
      runOps after c' rest = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads before (i :: rest)) (unitVec u)) ∧
      ∃ u, ¬ InSpan linXorMod (pureReads after rest) (unitVec u) := by
  classical
  induction ops generalizing initial cost with
  | nil =>
    let u : Fin 32 := 0
    obtain ⟨mask,_,he⟩ := hf u
    have h := congrFun he u
    change false = true at h
    cases h
  | cons i rest ih =>
    unfold runOps at hr
    cases hs : stepInst initial cost i with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨after,c'⟩
      rw [hs] at hr
      by_cases h : ∀ u, InSpan linXorMod (pureReads after rest) (unitVec u)
      · obtain ⟨pre,j,tail,b,c,n,d,hsplit,hpre,hj,htail,hfull,hmiss⟩ := ih hr h
        refine ⟨i :: pre,j,tail,b,c,n,d,by rw [hsplit]; rfl,?_,hj,htail,hfull,hmiss⟩
        simpa [runOps,hs] using hpre
      · refine ⟨[],i,rest,initial,cost,after,c',rfl,rfl,hs,hr,hf,?_⟩
        exact Classical.byContradiction (fun hn => h (fun u => Classical.byContradiction (fun hu => hn ⟨u,hu⟩)))

/-- The instruction after the last full-span boundary drops an original unit from
    the remaining pure reads. All memory and cost states are from the same run. -/
theorem boundary (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∃ pre i rest before c after c' f cf, p.ops = pre ++ i :: rest ∧
      runOps m 0 pre = some (before,c) ∧ stepInst before c i = some (after,c') ∧
      runOps after c' rest = some (f,cf) ∧
      collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost) ∧
      (∀ u, InSpan linXorMod (pureReads before (i :: rest)) (unitVec u)) ∧
      ∃ u, ¬ InSpan linXorMod (pureReads after rest) (unitVec u) := by
  obtain ⟨_,_,_,f,cf,hr,hcol⟩ := unpack_valid p hv
  obtain ⟨pre,i,rest,b,c,n,d,hsp,hpre,hi,ht,hfull,hmiss⟩ :=
    locate p.ops hr (fun u => inSpan_mem linXorMod _ (full_trace p hv u))
  exact ⟨pre,i,rest,b,c,n,d,f,cf,hsp,hpre,hi,ht,hcol,hfull,hmiss⟩

end Matmul4x4.Proofs.RankLossBoundary
end

section
namespace Matmul4x4.Proofs.RankLossGates

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths

private theorem dual_scaled_zero (dual : LinVec → Bool) (hz : dual vZero = false)
    {x : LinVec} (hx : dual x = false) (b : Bool) : dual (vScale b x) = false := by
  cases b
  · exact hz
  · have he : vScale true x = x := by funext i; simp [vScale]
    exact he ▸ hx

theorem product_projects_zero (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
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

/-- A critical head contributes its destination as a free port. Every later
    product has zero projected value if the dual annihilates its pure sources. -/
theorem single_seed_gate (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (head : Inst) (tail : List Inst) {m next : Mem} {c nextCost : Nat}
    (hs : stepInst m c head = some (next,nextCost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hk : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false) :
    ∀ pre i rest m₁ m₂ c₁ c₂, head :: tail = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts (rankLossProjection dual coord)
        [rankLossProjection dual coord ((memGet next (instDst head)).getD [])] i m₁ m₂ := by
  intro pre i rest m₁ m₂ c₁ c₂ hpost hpre hstep
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at hpost
    obtain ⟨rfl,rfl⟩ := hpost
    simp only [runOps,Option.some.injEq,Prod.mk.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    rw [hs, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl,rfl⟩ := hstep
    intro _ v hv
    exact inSpan_mem portSpace _ (by simp [hv])
  | cons j pre =>
    simp only [List.cons_append,List.cons.injEq] at hpost
    obtain ⟨rfl,htail⟩ := hpost
    simp only [runOps,hs] at hpre
    have hvd := runOps_preserves_validDeg pre hpre (stepInst_preserves_validDeg hd hs)
    intro hmul v hv
    cases i with
    | mul d s t =>
      have hz' := product_projects_zero dual coord hz ha hvd hstep
        (fun a w ha' hw hq => hk _ (htail ▸ SuffixTrace.read_mem pre rest hpre hstep ha' hw hq)) hv
      rw [hz']
      exact inSpan_zero portSpace _
    | add | sub | copy => contradiction

end Matmul4x4.Proofs.RankLossGates
end

section
namespace Matmul4x4.Proofs.SuffixSeparator

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.CutwidthM1

private theorem proj_add (ps : List Nat) (bs : List NatVec) (x y : NatVec) :
    projBasis ps bs (nvAdd x y) = nvAdd (projBasis ps bs x) (projBasis ps bs y) := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      funext i
      simp only [projBasis, ih]
      cases hx : x p <;> cases hy : y p <;>
        simp [nvAdd, hx, hy, bxor] <;>
        cases b i <;> cases projBasis ps bs x i <;> cases projBasis ps bs y i <;> rfl

private theorem linToNat_add (x y : LinVec) :
    linToNat (vAdd x y) = nvAdd (linToNat x) (linToNat y) := by
  funext i
  by_cases hi : i < 32 <;> simp [linToNat, nvAdd, vAdd, hi, bxor]

/-- A missing unit can be detected by one Boolean linear functional that
vanishes on the entire list of suffix operands. -/
theorem separate_unit (gs : List LinVec) (u : Fin 32)
    (hu : ¬ InSpan linXorMod gs (unitVec u)) :
    ∃ f : LinVec → Bool, f vZero = false ∧
      (∀ x y, f (vAdd x y) = bxor (f x) (f y)) ∧
      (∀ g ∈ gs, f g = false) ∧ f (unitVec u) = true := by
  let P (v : NatVec) := ∃ g ∈ gs, v = linToNat g
  have hsupp : ∀ v, P v → SuppLt 32 v := by
    rintro _ ⟨g, _, rfl⟩
    exact suppLt_linToNat g
  obtain ⟨_, hsub, hfix⟩ := buildEchelon_props 32 P hsupp
  let basis := extendEchelon 32 P 32 [] []
  let proj := projBasis basis.1 basis.2
  have hq : ∀ v, InSpan linXorMod gs (natToLin (proj v)) := by
    intro v
    apply projBasis_subspace (Q := fun b => InSpan linXorMod gs (natToLin b))
    · exact inSpan_zero linXorMod gs
    · intro x y hx hy
      exact inSpan_add linXorMod gs hx hy
    · apply hsub
      · exact inSpan_zero linXorMod gs
      · intro x y hx hy
        exact inSpan_add linXorMod gs hx hy
      · rintro _ ⟨g, hg, rfl⟩
        simpa only [natToLin_linToNat] using inSpan_mem linXorMod gs hg
  let residual (v : LinVec) := vAdd v (natToLin (proj (linToNat v)))
  have hne : ∃ i, unitVec u i ≠ natToLin (proj (linToNat (unitVec u))) i := by
    apply Classical.byContradiction
    intro h
    apply hu
    have he : unitVec u = natToLin (proj (linToNat (unitVec u))) := by
      funext i
      exact Classical.byContradiction (fun hn => h ⟨i, hn⟩)
    exact he ▸ hq (linToNat (unitVec u))
  obtain ⟨i, hi⟩ := hne
  let f (v : LinVec) := residual v i
  have hadd : ∀ x y, f (vAdd x y) = bxor (f x) (f y) := by
    intro x y
    simp only [f, residual, linToNat_add, proj, proj_add, natToLin_add, vAdd]
    cases x i <;> cases y i <;> cases natToLin (projBasis basis.1 basis.2 (linToNat x)) i <;>
      cases natToLin (projBasis basis.1 basis.2 (linToNat y)) i <;> rfl
  refine ⟨f, ?_, hadd, ?_, ?_⟩
  · have h := hadd vZero vZero
    change f vZero = bxor (f vZero) (f vZero) at h
    rw [bxor_self] at h
    exact h
  · intro g hg
    have he : linToNat g = proj (linToNat g) := hfix _ ⟨g, hg, rfl⟩
    change bxor (g i) (natToLin (proj (linToNat g)) i) = false
    rw [← he, natToLin_linToNat, bxor_self]
  · change bxor (unitVec u i) (natToLin (proj (linToNat (unitVec u))) i) = true
    exact (by decide : ∀ b c : Bool, b ≠ c → bxor b c = true) _ _ hi

end Matmul4x4.Proofs.SuffixSeparator
end

section
namespace Matmul4x4.Proofs.RankLossResult

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.RankLossPivots Matmul4x4.Proofs.SuffixTrace
open Matmul4x4.Proofs.CutwidthM1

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
    · simp only [rankLossProjection, linearPorts, dif_neg hj, hq]
      split
      · exact hz
      · rfl
  rwa [eq] at h

/-- At the last boundary where pure suffix reads still span all input units,
the linear and contracted quadratic output pivots share the same cut memory. -/
theorem rank_loss_live_with_pivot (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c' f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧ runOps next c' tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      36 ≤ (liveTau (i :: tail) p.outputs).length + (if isMulInst i then 1 else 0) := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  let proj := rankLossProjection dual coord
  let seeds := if isMulInst i then [proj ((memGet next (instDst i)).getD [])] else []
  have hg : ∀ pre j rest m₁ m₂ c₁ c₂, i :: tail = pre ++ j :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ j = some (m₂,c₂) →
      MulPorts proj seeds j m₁ m₂ := by
    intro front j rest before after cb ca split run step
    by_cases mul : isMulInst i = true
    · simpa [seeds, mul] using
        (RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
          front j rest before after cb ca split run step)
    · intro hj v hv
      cases front with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at split
        exact False.elim (mul (split.1 ▸ hj))
      | cons head front =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, ht'⟩ := split
        simp only [runOps, hs] at run
        have degrees := runOps_preserves_validDeg front run (stepInst_preserves_validDeg hd hs)
        cases j with
        | mul d s t =>
          have zero := RankLossGates.product_projects_zero dual coord hz hadd degrees step
            (fun a w ha hw hq => hkill _ (ht' ▸ SuffixTrace.read_mem front rest run step ha hw hq)) hv
          change InSpan portSpace seeds (rankLossProjection dual coord v)
          rw [zero]
          exact inSpan_zero portSpace _ 
        | add | sub | copy => contradiction
  have hcut := certified_suffix_live p (i :: tail) 36 proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col hcols _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)
  refine ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,⟨u,hu⟩,?_⟩
  cases hi : isMulInst i <;> simpa [seeds, hi] using hcut

theorem rank_loss_live (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c' f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧ runOps next c' tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      35 ≤ (liveTau (i :: tail) p.outputs).length := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,width⟩ :=
    rank_loss_live_with_pivot p hv
  exact ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,by split at width <;> omega⟩

theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,_,hs,ht,_,_,live⟩ := rank_loss_live p hv
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  obtain ⟨_, _, _, _, _, _, hcol⟩ := unpack_valid p hv
  have hout := (collectOutputs_props p.outputs hcol).2.1
  have hcut := suffix_exit_reads_ge S p (i :: tail) hrpost hout
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    simp only [opsReadsAbove, hp, sumList_append, sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.RankLossResult
end
