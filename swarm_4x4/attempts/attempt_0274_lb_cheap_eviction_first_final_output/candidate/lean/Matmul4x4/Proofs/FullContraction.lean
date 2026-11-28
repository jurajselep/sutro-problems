import Matmul4x4.Proofs.SuffixTrace
import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.FullContraction

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.SuffixTrace Matmul4x4.Proofs.CutwidthM1

variable {k : Nat}

/-- Test the 32 linear coordinates and any number of selected contractions of each
    quadratic component. For mixed intermediates both tests use the same
    cell and hence the same coefficient in a span representation. -/
def contractionPorts (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (v : Poly) (j : Nat) : Bool :=
  if h : j < 32 then lOfPoly v ⟨j,h⟩
  else if k : j - 32 < k then dual (iota (qOfPoly v) (coord ⟨j - 32,k⟩))
  else false

theorem contractionPorts_add (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    contractionPorts dual coord (polyAdd x y) =
      portSpace.add (contractionPorts dual coord x) (contractionPorts dual coord y) := by
  funext j
  change contractionPorts dual coord (polyAdd x y) j =
    bxor (contractionPorts dual coord x j) (contractionPorts dual coord y j)
  unfold contractionPorts
  split
  · simp [lOfPoly_polyAdd, vAdd]
  · split
    · rw [qOfPoly_polyAdd, ← hd]
      rfl
    · rfl

theorem contractionPorts_sub (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    contractionPorts dual coord (polySub x y) =
      portSpace.add (contractionPorts dual coord x) (contractionPorts dual coord y) := by
  funext j
  change contractionPorts dual coord (polySub x y) j =
    bxor (contractionPorts dual coord x j) (contractionPorts dual coord y j)
  unfold contractionPorts
  split
  · simp [lOfPoly_polySub, vAdd]
  · split
    · rw [qOfPoly_polySub, ← hd]
      rfl
    · rfl

private theorem dual_scaled_zero (dual : LinVec → Bool) (hz : dual vZero = false)
    {x : LinVec} (hx : dual x = false) (b : Bool) : dual (vScale b x) = false := by
  cases b
  · exact hz
  · have he : vScale true x = x := by funext i; simp [vScale]
    exact he ▸ hx

private theorem product_projects_zero (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    {m next : Mem} {c nextCost d s t : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c (.mul d s t) = some (next,nextCost))
    (hk : ∀ a v, a ∈ instSrcs (.mul d s t) → memGet m a = some v →
      qOfPoly v = qZero → dual (lOfPoly v) = false)
    {v : Poly} (hv : memGet next d = some v) :
    contractionPorts dual coord v = portSpace.zero := by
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
  change contractionPorts dual coord z j = false
  by_cases hj : j < 32
  · simp [contractionPorts, hj, hl, vZero]
  · simp [contractionPorts, hj, hzero]

/-- A critical head contributes its destination as a free port. Every later
    product has zero projected value if the dual annihilates its pure sources. -/
theorem single_seed_gate (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (head : Inst) (tail : List Inst) {m next : Mem} {c nextCost : Nat}
    (hs : stepInst m c head = some (next,nextCost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hk : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false) :
    ∀ pre i rest m₁ m₂ c₁ c₂, head :: tail = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts (contractionPorts dual coord)
        [contractionPorts dual coord ((memGet next (instDst head)).getD [])] i m₁ m₂ := by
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

private def portUnit (i : Fin (32 + k)) : Nat → Bool := fun j => i.val == j

def witnesses (k : Nat) : List (Nat → Bool) := (finList (32 + k)).map portUnit

theorem witnesses_len (k : Nat) : (witnesses k).length = 32 + k := by simp [witnesses, length_finList]

theorem witnesses_pivot (k i j : Nat) (hi : i < 32 + k) (_hj : j < 32 + k) :
    nthDef portSpace.zero (witnesses k) i j = (i == j) := by
  rw [show nthDef portSpace.zero (witnesses k) i = portUnit ⟨i,hi⟩ from
    nthDef_finList_map portSpace.zero portUnit ⟨i,hi⟩]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero :
    ∀ (i j : Fin 4) (x : Fin 32), lOfPoly (nthDef [] (expectedMatmulOutputs 4)
      (4*i.val+j.val)) x = false := by decide

private theorem lower_unit (i : Fin (32 + k)) (hi : i.val < 32) :
    linearPorts (unitVec ⟨i.val,hi⟩) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp only [linearPorts, hj, dite_true, unitVec, portUnit]
    change (j == i.val) = (i.val == j)
    exact BEq.comm
  · simp [linearPorts, portUnit, hj, show i.val ≠ j by omega]

private def outputPort (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (row col : Fin k → Fin 4) (t : Fin k) : Nat → Bool :=
  contractionPorts dual coord (nthDef [] (expectedMatmulOutputs 4)
    (4*(row t).val + (col t).val))

private def pivot (t : Fin k) : Fin (32 + k) := ⟨32 + t.val, by omega⟩

private theorem outputPort_eval (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (row col : Fin k → Fin 4) (t u : Fin k) :
    outputPort dual coord row col t (pivot u).val =
      dual (iota (cOut (row t) (col t)) (coord u)) := by
  have hlt : ¬32 + u.val < 32 := by omega
  simp [outputPort, pivot, contractionPorts, hlt, u.isLt, qOfPoly_expected]

private theorem portUnit_eval (t u : Fin k) :
    portUnit (pivot t) (pivot u).val = (t == u) := by
  by_cases h : t = u
  · simp [h, portUnit]
  · have h' : t.val ≠ u.val := fun e => h (Fin.ext e)
    exact (beq_false_of_ne' (show 32 + t.val ≠ 32 + u.val by omega)).trans
      (beq_false_of_ne' h).symm

private theorem upper_ports (dual : LinVec → Bool) (coord : Fin k → Fin 32)
    (row col : Fin k → Fin 4) (extraRow extraCol : Fin k)
    (hne : extraRow ≠ extraCol)
    (hp : ∀ j t : Fin k, (j ≠ extraRow ∨ t ≠ extraCol) →
      dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (t : Fin k) :
    let v := outputPort dual coord row col t
    portUnit (pivot t) = if t = extraRow ∧ v (pivot extraCol).val = true then
      portSpace.add v (portUnit (pivot extraCol)) else v := by
  dsimp only
  split
  next h =>
    funext j
    change portUnit (pivot t) j = bxor (outputPort dual coord row col t j)
      (portUnit (pivot extraCol) j)
    by_cases hj : 32 ≤ j ∧ j - 32 < k
    · let u : Fin k := ⟨j-32,hj.2⟩
      have he : j = (pivot u).val := by dsimp [pivot,u]; omega
      rw [he, portUnit_eval, portUnit_eval]
      by_cases hu : u = extraCol
      · rw [hu, h.2]
        have hd : t ≠ extraCol := fun e => hne (h.1.symm.trans e)
        rw [beq_false_of_ne' hd, beq_self_eq_true, bxor_self]
      · rw [outputPort_eval, hp t u (Or.inr hu), beq_false_of_ne' (Ne.symm hu), bxor_false]
    · have ht : 32 + t.val ≠ j := by omega
      have hc : 32 + extraCol.val ≠ j := by omega
      by_cases hlt : j < 32
      · simp [outputPort, contractionPorts, hlt, expected_linear_zero, portUnit, pivot, beq_false_of_ne' ht, beq_false_of_ne' hc, false_bxor]
      · have hk : ¬ j-32 < k := by omega
        simp [outputPort, contractionPorts, hlt, hk, portUnit, pivot, beq_false_of_ne' ht, beq_false_of_ne' hc, false_bxor]
  next h =>
    funext j
    by_cases hj : 32 ≤ j ∧ j - 32 < k
    · let u : Fin k := ⟨j-32,hj.2⟩
      have he : j = (pivot u).val := by dsimp [pivot,u]; omega
      rw [he, portUnit_eval]
      by_cases ht : t = extraRow
      · by_cases hu : u = extraCol
        · rw [hu]
          have hz : outputPort dual coord row col t (pivot extraCol).val = false := by
            cases hv : outputPort dual coord row col t (pivot extraCol).val
            · rfl
            · exact False.elim (h ⟨ht,hv⟩)
          rw [hz, beq_false_of_ne' (fun e => hne (ht.symm.trans e))]
        · rw [outputPort_eval, hp t u (Or.inr hu)]
      · rw [outputPort_eval, hp t u (Or.inl ht)]
    · have ht : 32 + t.val ≠ j := by omega
      by_cases hlt : j < 32
      · simp [outputPort, contractionPorts, hlt, expected_linear_zero, portUnit, pivot, beq_false_of_ne' ht]
      · have hk : ¬ j-32 < k := by omega
        simp [outputPort, contractionPorts, hlt, hk, portUnit, pivot, beq_false_of_ne' ht]

/-- The pure operand directions and the selected output contractions span the
    same list of coordinate units for every choice of cut generators. -/
theorem witnesses_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (coord : Fin k → Fin 32) (row col : Fin k → Fin 4) (extraRow extraCol : Fin k)
    (hne : extraRow ≠ extraCol)
    (hp : ∀ j t : Fin k, (j ≠ extraRow ∨ t ≠ extraCol) → dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (ops : List LinVec) (hunits : ∀ i : Fin 32, InSpan linXorMod ops (unitVec i))
    (gs : List (Nat → Bool)) (hreads : ∀ v ∈ ops, InSpan portSpace gs (linearPorts v))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (contractionPorts dual coord v)) :
    ∀ w ∈ witnesses k, InSpan portSpace gs w := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  by_cases hi : i.val < 32
  · rw [← lower_unit i hi]
    obtain ⟨mask, _, hm⟩ := hunits ⟨i.val,hi⟩
    rw [← hm]
    exact linearPorts_comb_span gs ops hreads mask
  · have outSpan (t : Fin k) :
        InSpan portSpace gs (contractionPorts dual coord
          (nthDef [] (expectedMatmulOutputs 4) (4*(row t).val + (col t).val))) := by
      let idx := 4*(row t).val + (col t).val
      obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
      rw [expectedMatmulOutputs4_len] at hlen
      have hidx : idx < p.outputs.length := by
        change 4*(row t).val + (col t).val < p.outputs.length
        omega
      exact hfinal _ (nthDef_mem 0 p.outputs idx hidx) _ (hout idx hidx)
    have lastSpan : InSpan portSpace gs (portUnit (pivot extraCol)) := by
      rw [upper_ports dual coord row col extraRow extraCol hne hp extraCol]
      have h : ¬ (extraCol = extraRow ∧
          outputPort dual coord row col extraCol (pivot extraCol).val = true) :=
        fun e => hne e.1.symm
      rw [ite_eq_right h]
      exact outSpan extraCol
    let t : Fin k := ⟨i.val-32, by omega⟩
    have hi' : i = pivot t := by apply Fin.ext; dsimp [pivot,t]; omega
    rw [hi', upper_ports dual coord row col extraRow extraCol hne hp t]
    split
    · exact inSpan_add portSpace gs (outSpan t) lastSpan
    · exact outSpan t

private theorem pure_read_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (coord : Fin k → Fin 32) {m f : Mem} {c cf : Nat} {post : List Inst}
    (hr : runOps m c post = some (f,cf)) (gs : List (Nat → Bool))
    (hreads : ∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (contractionPorts dual coord v)) :
    ∀ u ∈ pureReads m post, InSpan portSpace gs (linearPorts u) := by
  intro u hu
  obtain ⟨pre,i,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,rfl⟩ := reads_source hr hu
  have h := hreads pre i rest m₁ c₁ a v he hp ha hv
  have eq : contractionPorts dual coord v = linearPorts (lOfPoly v) := by
    funext j
    by_cases hj : j < 32
    · simp [hj, contractionPorts, linearPorts]
    · simp only [contractionPorts, linearPorts, dite_eq_right hj, hq]
      split
      · exact hz
      · rfl
  rwa [eq] at h

/-- Extra independent contraction ports increase the suffix read floor. -/
theorem reads_of_port_witnesses (p : Program) (S : Nat) (dual : LinVec → Bool)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (coord : Fin k → Fin 32) (row col : Fin k → Fin 4) (extraRow extraCol : Fin k)
    (hne : extraRow ≠ extraCol)
    (hports : ∀ j t : Fin k, (j ≠ extraRow ∨ t ≠ extraCol) → dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    {pre tail : List Inst} {i : Inst} {m next f : Mem} {c c' cf : Nat}
    (hp : p.ops = pre ++ i :: tail)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,c'))
    (ht : runOps next c' tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false) :
    32 + k - (S + 1) ≤ opsReadsAbove S p + exitReadsAbove S p := by
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let proj := contractionPorts dual coord
  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := single_seed_gate dual coord hz ha i tail hs hd hkill
  have hcut := certified_suffix_reads p (i :: tail) S (32 + k) proj
    (contractionPorts_add dual coord ha) (contractionPorts_sub dual coord ha)
    seeds hrpost hout hg (witnesses k) (witnesses_len k) (witnesses_pivot k) (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col extraRow extraCol hne hports _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  simp only [seeds, List.length_cons, List.length_nil] at hcut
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


private theorem contractA (dual : LinVec → Bool) (hz : dual vZero = false)
    (i j k t : Fin 4) :
    dual (iota (cOut i j) (bCoord k t)) =
      if j = t then dual (unitVec (aCoord i k)) else false := by
  have he : iota (cOut i j) (bCoord k t) =
      (if j = t then unitVec (aCoord i k) else vZero) := by
    funext x
    by_cases h : j = t <;> simpa [iota,h,vZero] using columnA_eval i k j t x
  rw [he]
  split
  · rfl
  · exact hz

private theorem contractB (dual : LinVec → Bool) (hz : dual vZero = false)
    (i j k t : Fin 4) :
    dual (iota (cOut i j) (aCoord t k)) =
      if i = t then dual (unitVec (bCoord k j)) else false := by
  have he : iota (cOut i j) (aCoord t k) =
      (if i = t then unitVec (bCoord k j) else vZero) := by
    funext x
    by_cases h : i = t <;> simpa [iota,h,vZero] using columnB_eval k j i t x
  rw [he]
  split
  · rfl
  · exact hz

private def HasFivePorts (dual : LinVec → Bool) : Prop :=
  ∃ (coord : Fin 5 → Fin 32) (row col : Fin 5 → Fin 4) (extraRow extraCol : Fin 5),
    extraRow ≠ extraCol ∧
    ∀ j t : Fin 5, (j ≠ extraRow ∨ t ≠ extraCol) →
      dual (iota (cOut (row j) (col j)) (coord t)) = (j == t)

private theorem mixed_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (i j k l : Fin 4) (ha : dual (unitVec (aCoord i k)) = true)
    (hb : dual (unitVec (bCoord l j)) = true) : HasFivePorts dual := by
  let r := if i = 0 then (1 : Fin 4) else 0
  have hr : i ≠ r := by
    intro h
    by_cases h0 : i = 0 <;> simp [r,h0] at h
  refine ⟨Fin.lastCases (aCoord r l) (bCoord k),
    Fin.lastCases r (fun _ => i), Fin.lastCases j id,
    Fin.last 4, j.castSucc, Ne.symm (Fin.ne_of_lt j.castSucc_lt_last), ?_⟩
  intro u v h
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, contractB dual hz, ite_true, hb, beq_self_eq_true]
    | cast v =>
      have hv : v ≠ j := by
        intro he
        subst v
        simp at h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, contractA dual hz,
        ite_eq_right (Ne.symm hv), beq_false_of_ne' (Ne.symm (Fin.ne_of_lt v.castSucc_lt_last))]
  | cast u =>
    induction v using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, id, contractB dual hz,
        ite_eq_right hr, beq_false_of_ne' (Fin.ne_of_lt u.castSucc_lt_last)]
    | cast v =>
      simp only [Fin.lastCases_castSucc, id, contractA dual hz]
      by_cases huv : u = v
      · subst v
        simp only [ite_true, ha, beq_self_eq_true]
      · rw [ite_eq_right huv, beq_false_of_ne' (fun he => huv (Fin.castSucc_inj.mp he))]

private theorem splitA_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (i r k l : Fin 4) (ha : dual (unitVec (aCoord i k)) = true)
    (hb : dual (unitVec (aCoord r k)) = false)
    (hc : dual (unitVec (aCoord r l)) = true) : HasFivePorts dual := by
  let z := (0 : Fin 4)
  refine ⟨Fin.lastCases (bCoord l z) (bCoord k),
    Fin.lastCases r (fun _ => i), Fin.lastCases z id,
    z.castSucc, Fin.last 4, Fin.ne_of_lt z.castSucc_lt_last, ?_⟩
  intro u v h
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, contractA dual hz, ite_true, hc, beq_self_eq_true]
    | cast v =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, contractA dual hz, hb,
        ite_self, beq_false_of_ne' (Ne.symm (Fin.ne_of_lt v.castSucc_lt_last))]
  | cast u =>
    induction v using Fin.lastCases with
    | last =>
      have hu : u ≠ z := by
        intro he
        subst u
        simp at h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, id, contractA dual hz,
        ite_eq_right hu, beq_false_of_ne' (Fin.ne_of_lt u.castSucc_lt_last)]
    | cast v =>
      simp only [Fin.lastCases_castSucc, id, contractA dual hz]
      by_cases huv : u = v
      · subst v
        simp only [ite_true, ha, beq_self_eq_true]
      · rw [ite_eq_right huv, beq_false_of_ne' (fun he => huv (Fin.castSucc_inj.mp he))]

private theorem splitB_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (j s k l : Fin 4) (ha : dual (unitVec (bCoord k j)) = true)
    (hb : dual (unitVec (bCoord k s)) = false)
    (hc : dual (unitVec (bCoord l s)) = true) : HasFivePorts dual := by
  let z := (0 : Fin 4)
  refine ⟨Fin.lastCases (aCoord z l) (fun t => aCoord t k),
    Fin.lastCases z id, Fin.lastCases s (fun _ => j),
    z.castSucc, Fin.last 4, Fin.ne_of_lt z.castSucc_lt_last, ?_⟩
  intro u v h
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, contractB dual hz, ite_true, hc, beq_self_eq_true]
    | cast v =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, contractB dual hz, hb,
        ite_self, beq_false_of_ne' (Ne.symm (Fin.ne_of_lt v.castSucc_lt_last))]
  | cast u =>
    induction v using Fin.lastCases with
    | last =>
      have hu : u ≠ z := by
        intro he
        subst u
        simp at h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, id, contractB dual hz,
        ite_eq_right hu, beq_false_of_ne' (Fin.ne_of_lt u.castSucc_lt_last)]
    | cast v =>
      simp only [Fin.lastCases_castSucc, id, contractB dual hz]
      by_cases huv : u = v
      · subst v
        simp only [ite_true, ha, beq_self_eq_true]
      · rw [ite_eq_right huv, beq_false_of_ne' (fun he => huv (Fin.castSucc_inj.mp he))]

/-- A nonzero binary matrix with no pair of distinct nonzero rows is an
    outer product. The same criterion applies to its transpose. -/
private theorem outer_product (matrix : Fin 4 → Fin 4 → Bool)
    (hnonzero : ∃ i k, matrix i k = true)
    (hnoSplit : ∀ i r k l, matrix i k = true → matrix r k = false →
      matrix r l = true → False) :
    ∃ u v : Fin 4 → Bool, (∃ i, u i = true) ∧ (∃ k, v k = true) ∧
      ∀ i k, matrix i k = (u i && v k) := by
  obtain ⟨r,l,hl⟩ := hnonzero
  let u : Fin 4 → Bool := fun i => decide (∃ k, matrix i k = true)
  refine ⟨u, matrix r, ⟨r, by simp [u]; exact ⟨l,hl⟩⟩, ⟨l,hl⟩, ?_⟩
  intro i k
  by_cases hi : ∃ j, matrix i j = true
  · have hu : u i = true := decide_eq_true hi
    simp only [hu, Bool.true_and]
    obtain ⟨j,hj⟩ := hi
    cases h1 : matrix i k <;> cases h2 : matrix r k
    · rfl
    · exact False.elim (hnoSplit r i k j h2 h1 hj)
    · exact False.elim (hnoSplit i r k l h1 h2 hl)
    · rfl
  · have hu : u i = false := decide_eq_false hi
    simp only [hu, Bool.false_and]
    cases hv : matrix i k
    · rfl
    · exact False.elim (hi ⟨k,hv⟩)

private theorem nonzero_coord (dual : LinVec → Bool)
    (hne : ∃ u, dual (unitVec u) = true) :
    (∃ i k, dual (unitVec (aCoord i k)) = true) ∨
    (∃ j k, dual (unitVec (bCoord k j)) = true) := by
  obtain ⟨u,hu⟩ := hne
  by_cases h : u.val < 16
  · let i : Fin 4 := ⟨u.val / 4, by omega⟩
    let k : Fin 4 := ⟨u.val % 4, by omega⟩
    have he : aCoord i k = u := by apply Fin.ext; simp [aCoord,i,k]; omega
    exact Or.inl ⟨i,k,he ▸ hu⟩
  · let j : Fin 4 := ⟨(u.val - 16) % 4, by omega⟩
    let k : Fin 4 := ⟨(u.val - 16) / 4, by omega⟩
    have he : bCoord k j = u := by apply Fin.ext; simp [bCoord,j,k]; omega
    exact Or.inr ⟨j,k,he ▸ hu⟩

/-- The unit coefficients of the separator form one nonzero outer product. -/
def RankOneSide (dual : LinVec → Bool) : Prop :=
  (∃ u v : Fin 4 → Bool, (∃ i, u i = true) ∧ (∃ k, v k = true) ∧
    (∀ i k, dual (unitVec (aCoord i k)) = (u i && v k)) ∧
    (∀ k j, dual (unitVec (bCoord k j)) = false)) ∨
  (∃ u v : Fin 4 → Bool, (∃ k, u k = true) ∧ (∃ j, v j = true) ∧
    (∀ k j, dual (unitVec (bCoord k j)) = (u k && v j)) ∧
    (∀ i k, dual (unitVec (aCoord i k)) = false))

private theorem shape_of_no_five (dual : LinVec → Bool) (hz : dual vZero = false)
    (hne : ∃ u, dual (unitVec u) = true) (hf : ¬ HasFivePorts dual) :
    RankOneSide dual := by
  rcases nonzero_coord dual hne with hA | hB
  · obtain ⟨i,k,hik⟩ := hA
    obtain ⟨u,v,hu,hv,hprod⟩ := outer_product (fun r l => dual (unitVec (aCoord r l)))
      ⟨i,k,hik⟩ (fun r s l m h₁ h₂ h₃ => hf (splitA_ports dual hz r s l m h₁ h₂ h₃))
    refine Or.inl ⟨u,v,hu,hv,hprod,?_⟩
    intro l j
    cases hj : dual (unitVec (bCoord l j))
    · rfl
    · exact False.elim (hf (mixed_ports dual hz i j k l hik hj))
  · obtain ⟨j,k,hkj⟩ := hB
    obtain ⟨v,u,hv,hu,hprod⟩ := outer_product (fun s l => dual (unitVec (bCoord l s)))
      ⟨j,k,hkj⟩ (fun r s l m h₁ h₂ h₃ => hf (splitB_ports dual hz r s l m h₁ h₂ h₃))
    refine Or.inr ⟨u,v,hu,hv,fun l s => ?_,?_⟩
    · rw [hprod s l, Bool.and_comm]
    · intro i l
      cases hi : dual (unitVec (aCoord i l))
      · rfl
      · exact False.elim (hf (mixed_ports dual hz i j l k hi hkj))

/-- With at most ten reads above address 25, every nonzero separator at the
    full-span rank-loss boundary has rank one on a single input matrix. -/
theorem separator_rank_one (p : Program) (dual : LinVec → Bool)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ u, dual (unitVec u) = true)
    {pre tail : List Inst} {i : Inst} {m next f : Mem} {c c' cf : Nat}
    (hp : p.ops = pre ++ i :: tail)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,c'))
    (ht : runOps next c' tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (hreads : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    RankOneSide dual := by
  apply shape_of_no_five dual hz hne
  rintro ⟨coord,row,col,extraRow,extraCol,hd,hports⟩
  have h := reads_of_port_witnesses p 25 dual hz ha coord row col extraRow extraCol hd hports
    hp hr hs ht hcol hfull hkill
  omega

end Matmul4x4.Proofs.FullContraction
