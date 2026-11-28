import Matmul4x4.Proofs.RankLossPivots
import Matmul4x4.Proofs.SuffixTrace

namespace Matmul4x4.Proofs.StaggeredCut

open Spec Algebra SpaceTime Pigeonhole TierDecomp LoomisWhitney FourUse
open DependencyPaths RankLossPivots SuffixTrace CutwidthM1

def aIndex (row k : Fin 4) : Fin 32 := ⟨4 * row.val + k.val, by omega⟩
def bIndex (k col : Fin 4) : Fin 32 := ⟨16 + 4 * k.val + col.val, by omega⟩

/-- Each output column can choose its own eliminated inner direction. -/
def selectedForm (row : Fin 4) (inner : Fin 4 → Fin 4) (v : Poly) (j : Nat) : Bool :=
  if h : j < 32 then lOfPoly v ⟨j, h⟩
  else if h : j - 32 < 4 then
    let col : Fin 4 := ⟨j - 32, h⟩
    qOfPoly v (aIndex row (inner col)) (bIndex (inner col) col)
  else false

theorem selectedForm_add (row : Fin 4) (inner : Fin 4 → Fin 4) (v w : Poly) :
    selectedForm row inner (polyAdd v w) =
      portSpace.add (selectedForm row inner v) (selectedForm row inner w) := by
  funext j
  by_cases h : j < 32
  · simp [selectedForm, portSpace, h, lOfPoly_polyAdd, vAdd]
  · by_cases h' : j - 32 < 4
    · simp [selectedForm, portSpace, h, h', qOfPoly_polyAdd, qAdd]
    · simp [selectedForm, portSpace, h, h', bxor_false]

theorem selectedForm_sub (row : Fin 4) (inner : Fin 4 → Fin 4) (v w : Poly) :
    selectedForm row inner (polySub v w) =
      portSpace.add (selectedForm row inner v) (selectedForm row inner w) := by
  funext j
  by_cases h : j < 32
  · simp [selectedForm, portSpace, h, lOfPoly_polySub, vAdd]
  · by_cases h' : j - 32 < 4
    · simp [selectedForm, portSpace, h, h', qOfPoly_polySub, qAdd]
    · simp [selectedForm, portSpace, h, h', bxor_false]

theorem late_product_killed (row : Fin 4) (inner : Fin 4 → Fin 4)
    {d s t c cn : Nat} {m next : Mem} {v : Poly}
    (hd : ∀ a w, memGet m a = some w → ValidDeg w)
    (hs : stepInst m c (.mul d s t) = some (next, cn))
    (hv : memGet next d = some v)
    (hk : ∀ a w, a ∈ instSrcs (.mul d s t) → memGet m a = some w →
      qOfPoly w = qZero → ∀ col, lOfPoly w (aIndex row (inner col)) = false) :
    selectedForm row inner v = portSpace.zero := by
  obtain ⟨x, y, z, hx, hy, hp, rfl⟩ := stepInst_mul_inv hs
  simp only [memGet_memSet_eq, Option.some.injEq] at hv
  subst v
  obtain ⟨_, hl, hq, hclean⟩ := polyMulChecked_props (hd s x hx) (hd t y hy) hp
  funext j
  change selectedForm row inner z j = false
  by_cases hj : j < 32
  · simp [selectedForm, hj, hl, vZero]
  · by_cases hf : j - 32 < 4
    · let col : Fin 4 := ⟨j - 32, hf⟩
      simp only [selectedForm, hj, hf, dite_eq_left]
      change qOfPoly z (aIndex row (inner col)) (bIndex (inner col) col) = false
      by_cases hz : qOfPoly z = qZero
      · simp [hz, qZero]
      · obtain ⟨hxq, hyq⟩ := hclean hz
        rw [hq]
        simp [wedge, hk s x (by simp [instSrcs]) hx hxq col,
          hk t y (by simp [instSrcs]) hy hyq col, bxor_false]
    · simp [selectedForm, hj, hf]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem output_coefficient :
    ∀ (row col atCol k : Fin 4),
      cOut row col (aIndex row k) (bIndex k atCol) = (col == atCol) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem output_linear_zero :
    ∀ (row col : Fin 4) (x : Fin 32),
      lOfPoly (nthDef [] (expectedMatmulOutputs 4) (4 * row.val + col.val)) x = false := by
  decide

private theorem selected_witnesses (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (row : Fin 4) (inner : Fin 4 → Fin 4) (ops : List LinVec)
    (hunits : ∀ i : Fin 32, InSpan linXorMod ops (unitVec i))
    (gs : List (Nat → Bool)) (hreads : ∀ v ∈ ops, InSpan portSpace gs (linearPorts v))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (selectedForm row inner v)) :
    ∀ w ∈ witnesses, InSpan portSpace gs w := by
  -- The first 32 pivots are recovered from pure reads by XOR.
  have comb_read : ∀ (xs : List LinVec), (∀ v ∈ xs, InSpan portSpace gs (linearPorts v)) →
      ∀ mask, InSpan portSpace gs (linearPorts (comb linXorMod xs mask)) := by
    intro xs
    induction xs with
    | nil =>
      intro _ mask
      have eq : linearPorts (comb linXorMod [] 0) = portSpace.zero := by
        funext j
        by_cases hj : j < 32 <;> simp [comb, linXorMod, vZero, linearPorts, portSpace, hj]
      rw [show comb linXorMod [] mask = comb linXorMod [] 0 from rfl, eq]
      exact inSpan_zero portSpace gs
    | cons x xs ih =>
      intro hm mask
      have ht := ih (fun v hv => hm v (List.Mem.tail _ hv)) (mask / 2)
      simp only [comb]
      split
      · have eq (y : LinVec) :
            linearPorts (vAdd x y) = portSpace.add (linearPorts x) (linearPorts y) := by
          funext j
          by_cases hj : j < 32 <;> simp [linearPorts, portSpace, vAdd, hj] <;> rfl
        change InSpan portSpace gs (linearPorts (vAdd x _))
        rw [eq]
        exact inSpan_add portSpace gs (hm x (List.Mem.head _)) ht
      · exact ht
  intro w hw
  unfold witnesses at hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  by_cases hi : i.val < 32
  · let u : Fin 32 := ⟨i.val, hi⟩
    obtain ⟨mask, _, he⟩ := hunits u
    have eq : linearPorts (unitVec u) = (fun j : Nat => i.val == j) := by
      funext j
      by_cases hj : j < 32
      · simp only [linearPorts, hj, dite_eq_left, unitVec, u]
        change (j == i.val) = (i.val == j)
        exact BEq.comm
      · simp [linearPorts, hj, show i.val ≠ j by omega]
    change InSpan portSpace gs (fun j : Nat => i.val == j)
    rw [← eq, ← he]
    exact comb_read ops hreads mask
  · let col : Fin 4 := ⟨i.val - 32, by omega⟩
    let idx := 4 * row.val + col.val
    obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
    rw [expectedMatmulOutputs4_len] at hlen
    have hidx : idx < p.outputs.length := by
      change 4 * row.val + col.val < p.outputs.length
      omega
    have hm := hfinal _ (nthDef_mem 0 p.outputs idx hidx) _ (hout idx hidx)
    have eq : selectedForm row inner (nthDef [] (expectedMatmulOutputs 4) idx) =
        (fun j : Nat => i.val == j) := by
      funext j
      by_cases hj : j < 32
      · simp [selectedForm, hj, idx, output_linear_zero, show i.val ≠ j by omega]
      · by_cases hk : j - 32 < 4
        · simp only [selectedForm, hj, hk, dite_eq_left, idx, qOfPoly_expected,
            output_coefficient]
          change (i.val - 32 == j - 32) = (i.val == j)
          by_cases h : i.val = j
          · simp [h]
          · rw [beq_false_of_ne' (show i.val - 32 ≠ j - 32 by omega), beq_false_of_ne' h]
        · simp [selectedForm, hj, hk, show i.val ≠ j by omega]
    rw [eq] at hm
    exact hm

/-- Four selected coordinates survive every suffix product, while 32 linear
    directions are demanded by pure reads of that same suffix. -/
theorem selected_reads (p : Program) (post : List Inst) (S : Nat)
    (row : Fin 4) (inner : Fin 4 → Fin 4)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hfull : ∀ u, InSpan linXorMod (pureReads m post) (unitVec u))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁, c₁) →
      stepInst m₁ c₁ i = some (m₂, c₂) → MulPorts (selectedForm row inner) [] i m₁ m₂) :
    36 - S ≤ countGt S (allSrcs post) + exitReadsAbove S p := by
  have h := certified_suffix_reads p post S 36 (selectedForm row inner)
    (selectedForm_add row inner) (selectedForm_sub row inner) [] hr hout hgate
    witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      apply selected_witnesses p hc row inner _ hfull gs _ hfinal
      intro u hu
      obtain ⟨pre, i, rest, m₁, c₁, a, v, he, hp, ha, hv, hq, rfl⟩ := reads_source hr hu
      have eq : selectedForm row inner v = linearPorts (lOfPoly v) := by
        funext j
        by_cases hj : j < 32
        · simp [selectedForm, hj, linearPorts]
        · by_cases hk : j - 32 < 4 <;>
            simp [selectedForm, hj, hk, linearPorts, hq, qZero]
      rw [← eq]
      exact hreads pre i rest m₁ c₁ a v he hp ha hv)
  simpa using h

/-- At a horizon just beyond two heads, the heads are tested separately.
    The later suffix is allowed arbitrary pairings of its operand directions. -/
theorem two_head_reads (p : Program) (first second : Inst) (tail : List Inst) (S : Nat)
    (row : Fin 4) (inner : Fin 4 → Fin 4)
    {m mid after f : Mem} {c cm ca cf : Nat}
    (hr : runOps m c (first :: second :: tail) = some (f, cf))
    (hfirst : stepInst m c first = some (mid, cm))
    (hsecond : stepInst mid cm second = some (after, ca))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hd : ∀ a v, memGet after a = some v → ValidDeg v)
    (hfull : ∀ u, InSpan linXorMod (pureReads m (first :: second :: tail)) (unitVec u))
    (h₁ : MulPorts (selectedForm row inner) [] first m mid)
    (h₂ : MulPorts (selectedForm row inner) [] second mid after)
    (hlate : ∀ u ∈ pureReads after tail, ∀ col, u (aIndex row (inner col)) = false) :
    36 - S ≤ countGt S (allSrcs (first :: second :: tail)) + exitReadsAbove S p := by
  apply selected_reads p _ S row inner hr hc hout hfull
  intro pre i rest m₁ m₂ c₁ c₂ he hp hs
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [hfirst, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact h₁
  | cons k pre =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [runOps, hfirst] at hp
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [hsecond, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact h₂
    | cons k pre =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      simp only [runOps, hsecond] at hp
      intro hm v hv
      cases i with
      | mul d s t =>
        rw [late_product_killed row inner (runOps_preserves_validDeg pre hp hd) hs hv
          (fun a w ha hw hq => hlate _ (he ▸ read_mem pre rest hp hs ha hw hq))]
        exact inSpan_zero portSpace []
      | add | sub | copy => contradiction

end Matmul4x4.Proofs.StaggeredCut
