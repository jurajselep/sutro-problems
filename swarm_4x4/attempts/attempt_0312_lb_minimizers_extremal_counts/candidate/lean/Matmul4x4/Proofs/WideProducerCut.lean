import Matmul4x4.Proofs.RankLossPivots
import Matmul4x4.Proofs.SuffixSeparator
import Matmul4x4.Proofs.RankLossBoundary

namespace Matmul4x4.Proofs.WideProducerCut

open Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse LoomisWhitney
open DependencyPaths SuffixTrace CutwidthM1 RankLossPivots

def contract (dual : LinVec → Bool) (q : QuadForm) : LinVec :=
  fun j => dual (iota q j)

theorem contract_add (dual : LinVec → Bool)
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : QuadForm) :
    contract dual (qAdd x y) = vAdd (contract dual x) (contract dual y) := by
  funext j
  exact hd _ _

def wideProjection (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool)
    (v : Poly) (j : Nat) : Bool :=
  if h : j < 32 then lOfPoly v ⟨j,h⟩
  else if k : j - 32 < 5 then obs ⟨j - 32,k⟩ (contract dual (qOfPoly v))
  else false

theorem wideProjection_add (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool)
    (ho : ∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y))
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    wideProjection dual obs (polyAdd x y) =
      portSpace.add (wideProjection dual obs x) (wideProjection dual obs y) := by
  funext j
  change wideProjection dual obs (polyAdd x y) j =
    bxor (wideProjection dual obs x j) (wideProjection dual obs y j)
  unfold wideProjection
  split
  · simp [lOfPoly_polyAdd, vAdd]
  · split
    · rw [qOfPoly_polyAdd, contract_add dual hd, ho]
    · rfl

theorem wideProjection_sub (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool)
    (ho : ∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y))
    (hd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) (x y : Poly) :
    wideProjection dual obs (polySub x y) =
      portSpace.add (wideProjection dual obs x) (wideProjection dual obs y) := by
  funext j
  change wideProjection dual obs (polySub x y) j =
    bxor (wideProjection dual obs x j) (wideProjection dual obs y j)
  unfold wideProjection
  split
  · simp [lOfPoly_polySub, vAdd]
  · split
    · rw [qOfPoly_polySub, contract_add dual hd, ho]
    · rfl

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

private def portUnit (i : Fin 37) : Nat → Bool := fun j => i.val == j

def witnesses : List (Nat → Bool) := (finList 37).map portUnit

theorem witnesses_len : witnesses.length = 37 := by simp [witnesses, length_finList]

theorem witnesses_pivot (i j : Nat) (hi : i < 37) (_hj : j < 37) :
    nthDef portSpace.zero witnesses i j = (i == j) := by
  rw [show nthDef portSpace.zero witnesses i = portUnit ⟨i,hi⟩ from
    nthDef_finList_map portSpace.zero portUnit ⟨i,hi⟩]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero :
    ∀ (i j : Fin 4) (x : Fin 32), lOfPoly (nthDef [] (expectedMatmulOutputs 4)
      (4*i.val+j.val)) x = false := by decide

private theorem lower_unit (i : Fin 37) (hi : i.val < 32) :
    linearPorts (unitVec ⟨i.val,hi⟩) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp only [linearPorts, hj, dite_true, unitVec, portUnit]
    change (j == i.val) = (i.val == j)
    exact BEq.comm
  · simp [linearPorts, portUnit, hj, show i.val ≠ j by omega]

private theorem upper_unit (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool)
    (row col : Fin 5 → Fin 4)
    (hp : ∀ j t : Fin 5, obs t (contract dual (cOut (row j) (col j))) = (j == t))
    (i : Fin 37) (hi : 32 ≤ i.val) (t : Fin 5) (ht : t.val = i.val - 32) :
    wideProjection dual obs (nthDef [] (expectedMatmulOutputs 4)
      (4*(row t).val + (col t).val)) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp [wideProjection, portUnit, hj, expected_linear_zero, show i.val ≠ j by omega]
  · by_cases hk : j - 32 < 5
    · simp only [wideProjection, hj, dite_false, hk, dite_true, qOfPoly_expected, hp, portUnit]
      change (t.val == j - 32) = (i.val == j)
      by_cases hij : i.val = j
      · simp [ht, hij]
      · have hdiff : t.val ≠ j-32 := by omega
        rw [beq_false_of_ne' hdiff, beq_false_of_ne' hij]
    · simp [wideProjection, portUnit, hj, hk, show i.val ≠ j by omega]

/-- The pure operand directions and five observed output contractions span the
    same list of 37 coordinate units for every choice of cut generators. -/
theorem witnesses_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4)
    (hp : ∀ j t : Fin 5, obs t (contract dual (cOut (row j) (col j))) = (j == t))
    (ops : List LinVec) (hunits : ∀ i : Fin 32, InSpan linXorMod ops (unitVec i))
    (gs : List (Nat → Bool)) (hreads : ∀ v ∈ ops, InSpan portSpace gs (linearPorts v))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (wideProjection dual obs v)) :
    ∀ w ∈ witnesses, InSpan portSpace gs w := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  by_cases hi : i.val < 32
  · rw [← lower_unit i hi]
    obtain ⟨mask, _, hm⟩ := hunits ⟨i.val,hi⟩
    rw [← hm]
    exact linearPorts_comb_span gs ops hreads mask
  · let t : Fin 5 := ⟨i.val-32, by omega⟩
    rw [← upper_unit dual obs row col hp i (by omega) t rfl]
    let idx := 4*(row t).val + (col t).val
    obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
    rw [expectedMatmulOutputs4_len] at hlen
    have hidx : idx < p.outputs.length := by
      change 4*(row t).val + (col t).val < p.outputs.length
      omega
    exact hfinal _ (nthDef_mem 0 p.outputs idx hidx) _ (hout idx hidx)

private theorem dual_scaled_zero (dual : LinVec → Bool) (hz : dual vZero = false)
    {x : LinVec} (hx : dual x = false) (b : Bool) : dual (vScale b x) = false := by
  cases b
  · exact hz
  · have he : vScale true x = x := by funext i; simp [vScale]
    exact he ▸ hx

private theorem product_projects_zero (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool)
    (ho : ∀ t, obs t vZero = false)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    {m next : Mem} {c nextCost d s t : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c (.mul d s t) = some (next,nextCost))
    (hk : ∀ a v, a ∈ instSrcs (.mul d s t) → memGet m a = some v →
      qOfPoly v = qZero → dual (lOfPoly v) = false)
    {v : Poly} (hv : memGet next d = some v) :
    wideProjection dual obs v = portSpace.zero := by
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
  have hcz : contract dual (qOfPoly z) = vZero := funext hzero
  funext j
  change wideProjection dual obs z j = false
  by_cases hj : j < 32
  · simp [wideProjection, hj, hl, vZero]
  · simp [wideProjection, hj, hcz, ho]

/-- A critical head contributes its destination as a free port. Every later
    product has zero projected value if the dual annihilates its pure sources. -/
theorem single_seed_gate (dual : LinVec → Bool) (obs : Fin 5 → LinVec → Bool)
    (ho : ∀ t, obs t vZero = false)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (head : Inst) (tail : List Inst) {m next : Mem} {c nextCost : Nat}
    (hs : stepInst m c head = some (next,nextCost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hk : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false) :
    ∀ pre i rest m₁ m₂ c₁ c₂, head :: tail = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts (wideProjection dual obs)
        [wideProjection dual obs ((memGet next (instDst head)).getD [])] i m₁ m₂ := by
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
      have hz' := product_projects_zero dual obs ho hz ha hvd hstep
        (fun a w ha' hw hq => hk _ (htail ▸ SuffixTrace.read_mem pre rest hpre hstep ha' hw hq)) hv
      rw [hz']
      exact inSpan_zero portSpace _
    | add | sub | copy => contradiction

private theorem pure_read_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (obs : Fin 5 → LinVec → Bool)
    (ho : ∀ t, obs t vZero = false) {m f : Mem} {c cf : Nat} {post : List Inst}
    (hr : runOps m c post = some (f,cf)) (gs : List (Nat → Bool))
    (hreads : ∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (wideProjection dual obs v)) :
    ∀ u ∈ pureReads m post, InSpan portSpace gs (linearPorts u) := by
  intro u hu
  obtain ⟨pre,i,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,rfl⟩ := reads_source hr hu
  have h := hreads pre i rest m₁ c₁ a v he hp ha hv
  have eq : wideProjection dual obs v = linearPorts (lOfPoly v) := by
    funext j
    by_cases hj : j < 32
    · simp [hj, wideProjection, linearPorts]
    · simp only [wideProjection, linearPorts, dite_eq_right hj, hq]
      split
      · exact ho _ ▸ congrArg (obs _) (show contract dual qZero = vZero from funext fun _ => hz)
      · rfl
  rwa [eq] at h

/-- Thirty-two pure-read coordinates and five contracted output coordinates
    need 37 ports. The head may supply one fresh recomputed product. -/
theorem five_ports (p : Program) (S : Nat) (pre tail : List Inst) (i : Inst)
    {m next f : Mem} {c cn cf : Nat}
    (hp : p.ops = pre ++ i :: tail)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4)
    (ho : ∀ t, obs t vZero = false)
    (hoadd : ∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y))
    (hcols : ∀ j t, obs t (contract dual (cOut (row j) (col j))) = (j == t)) :
    36 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let proj := wideProjection dual obs
  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := single_seed_gate dual obs ho hz hadd i tail hs hd hkill
  have hcut := certified_suffix_reads p (i :: tail) S 37 proj
    (wideProjection_add dual obs hoadd hadd) (wideProjection_sub dual obs hoadd hadd)
    seeds hrpost hout hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual obs row col hcols _ hfull gs
        (pure_read_ports dual hz obs ho hrpost gs hreads) hfinal)
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs,
        Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs]
  simp only [seeds, List.length_cons, List.length_nil] at hcut
  omega

def aCoord (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
def bCoord (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem iota_b (i k j t : Fin 4) :
    iota (cOut i j) (bCoord k t) = (if j = t then unitVec (aCoord i k) else vZero) := by
  have h : ∀ i k j t : Fin 4, ∀ x : Fin 32,
      cOut i j (bCoord k t) x = (if j = t then unitVec (aCoord i k) x else false) := by
    decide
  funext x
  by_cases e : j = t <;> simpa [iota, e, vZero] using h i k j t x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem iota_a (i k j t : Fin 4) :
    iota (cOut i j) (aCoord t k) = (if i = t then unitVec (bCoord k j) else vZero) := by
  have h : ∀ i k j t : Fin 4, ∀ x : Fin 32,
      cOut i j (aCoord t k) x = (if i = t then unitVec (bCoord k j) x else false) := by
    decide
  funext x
  by_cases e : i = t <;> simpa [iota, e, vZero] using h i k j t x

/-- Append an observed output to a four-output certificate. Correct the four
    original observations by the new one to clear the new column. -/
private theorem append_observation (dual : LinVec → Bool)
    (r c : Fin 4 → Fin 4) (r₅ c₅ : Fin 4)
    (read : Fin 4 → LinVec → Bool) (extra : LinVec → Bool)
    (hrz : ∀ t, read t vZero = false) (hez : extra vZero = false)
    (hra : ∀ t x y, read t (vAdd x y) = bxor (read t x) (read t y))
    (hea : ∀ x y, extra (vAdd x y) = bxor (extra x) (extra y))
    (hp : ∀ j t, read t (contract dual (cOut (r j) (c j))) = (j == t))
    (he : ∀ j, extra (contract dual (cOut (r j) (c j))) = false)
    (he₅ : extra (contract dual (cOut r₅ c₅)) = true) :
    ∃ (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4),
      (∀ t, obs t vZero = false) ∧
      (∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y)) ∧
      (∀ j t, obs t (contract dual (cOut (row j) (col j))) = (j == t)) := by
  let last := contract dual (cOut r₅ c₅)
  let lift (base : Fin 4 → Fin 4) (final : Fin 4) (j : Fin 5) : Fin 4 :=
    if h : j.val < 4 then base ⟨j.val,h⟩ else final
  let obs (t : Fin 5) (v : LinVec) :=
    if h : t.val < 4 then bxor (read ⟨t.val,h⟩ v)
      (extra v && read ⟨t.val,h⟩ last) else extra v
  refine ⟨obs,lift r r₅,lift c c₅,?_,?_,?_⟩
  · intro t
    by_cases h : t.val < 4 <;> simp [obs,h,hrz,hez,bxor_false]
  · intro t x y
    by_cases h : t.val < 4
    · simp only [obs,h,dite_true,hra,hea]
      cases read ⟨t.val,h⟩ x <;> cases read ⟨t.val,h⟩ y <;>
        cases extra x <;> cases extra y <;> cases read ⟨t.val,h⟩ last <;> rfl
    · simp [obs,h,hea]
  · intro j t
    by_cases hj : j.val < 4 <;> by_cases ht : t.val < 4
    · simpa [lift,obs,hj,ht,he,bxor_false] using (show _ = (j == t) from hp ⟨j.val,hj⟩ ⟨t.val,ht⟩)
    · have hne : j ≠ t := fun e => ht (e ▸ hj)
      simp [lift,obs,hj,ht,he,hne]
    · have hne : j ≠ t := fun e => hj (e.symm ▸ ht)
      simp [lift,obs,hj,ht,he₅,last,bxor_self,hne]
    · have hEq : j = t := Fin.ext (by omega)
      simp [lift,obs,ht,he₅,hEq]

/-- A loss functional seeing both inputs gives four outputs from a row and
    another output from a different row. The fifth observation is on the
    opposite input side from the first four. -/
theorem mixed_pivots (dual : LinVec → Bool) (hz : dual vZero = false)
    (i k l j : Fin 4)
    (hA : dual (unitVec (aCoord i k)) = true)
    (hB : dual (unitVec (bCoord l j)) = true) :
    ∃ (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4),
      (∀ t, obs t vZero = false) ∧
      (∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y)) ∧
      (∀ j t, obs t (contract dual (cOut (row j) (col j))) = (j == t)) := by
  let other : Fin 4 := if i = 0 then 1 else 0
  have hn : i ≠ other := by
    by_cases hi : i = 0 <;> simp [other,hi]
  apply append_observation dual (fun _ => i) id other j
    (fun t v => v (bCoord k t)) (fun v => v (aCoord other l))
    (fun _ => rfl) rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
  · intro a b
    change dual (iota (cOut i a) (bCoord k b)) = (a == b)
    rw [iota_b]
    by_cases eq : a = b <;> simp [eq,hA,hz]
  · intro a
    change dual (iota (cOut i a) (aCoord other l)) = false
    simp [iota_a, hn, hz]
  · change dual (iota (cOut other j) (aCoord other l)) = true
    simp [iota_a, hB]
/-- A nonsingular two-by-two minor of the A-side loss functional produces
    a fifth output. XOR two contraction coordinates to annihilate the
    four outputs on the first row. -/
theorem a_minor_pivots (dual : LinVec → Bool) (hz : dual vZero = false)
    (i t k l : Fin 4) (hA : dual (unitVec (aCoord i k)) = true)
    (hminor : bxor (dual (unitVec (aCoord t l)))
      (dual (unitVec (aCoord i l)) && dual (unitVec (aCoord t k))) = true) :
    ∃ (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4),
      (∀ t, obs t vZero = false) ∧
      (∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y)) ∧
      (∀ j t, obs t (contract dual (cOut (row j) (col j))) = (j == t)) := by
  let c := dual (unitVec (aCoord i l))
  let extra (v : LinVec) := bxor (v (bCoord l 0)) (c && v (bCoord k 0))
  apply append_observation dual (fun _ => i) id t 0
    (fun j v => v (bCoord k j)) extra
    (fun _ => rfl) (by simp [extra,vZero,bxor]) (fun _ _ _ => rfl)
  · intro x y
    dsimp only [extra, vAdd]
    cases c <;> cases x (bCoord l 0) <;> cases y (bCoord l 0) <;>
      cases x (bCoord k 0) <;> cases y (bCoord k 0) <;> rfl
  · intro a b
    change dual (iota (cOut i a) (bCoord k b)) = (a == b)
    rw [iota_b]
    by_cases eq : a = b <;> simp [eq,hA,hz]
  · intro j
    unfold extra contract
    rw [iota_b, iota_b]
    by_cases hj : j = 0 <;> simp [hj,hA,hz,c,bxor_self]
  · unfold extra contract
    rw [iota_b, iota_b]
    simpa [c] using hminor

/-- A nonsingular two-by-two minor of the B-side loss functional supplies
    the fifth output in the transposed construction. -/
theorem b_minor_pivots (dual : LinVec → Bool) (hz : dual vZero = false)
    (j t k l : Fin 4) (hB : dual (unitVec (bCoord k j)) = true)
    (hminor : bxor (dual (unitVec (bCoord l t)))
      (dual (unitVec (bCoord l j)) && dual (unitVec (bCoord k t))) = true) :
    ∃ (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4),
      (∀ t, obs t vZero = false) ∧
      (∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y)) ∧
      (∀ j t, obs t (contract dual (cOut (row j) (col j))) = (j == t)) := by
  let c := dual (unitVec (bCoord l j))
  let extra (v : LinVec) := bxor (v (aCoord 0 l)) (c && v (aCoord 0 k))
  apply append_observation dual id (fun _ => j) 0 t
    (fun i v => v (aCoord i k)) extra
    (fun _ => rfl) (by simp [extra,vZero,bxor]) (fun _ _ _ => rfl)
  · intro x y
    dsimp only [extra, vAdd]
    cases c <;> cases x (aCoord 0 l) <;> cases y (aCoord 0 l) <;>
      cases x (aCoord 0 k) <;> cases y (aCoord 0 k) <;> rfl
  · intro a b
    change dual (iota (cOut a j) (aCoord b k)) = (a == b)
    rw [iota_a]
    by_cases eq : a = b <;> simp [eq,hB,hz]
  · intro i
    unfold extra contract
    rw [iota_a, iota_a]
    by_cases hi : i = 0 <;> simp [hi,hB,hz,c,bxor_self]
  · unfold extra contract
    rw [iota_a, iota_a]
    simpa [c] using hminor

/-- A loss functional supported on a single input matrix with outer-product
    coefficient matrix. Nonzero status is supplied by the separator. -/
def OneSidedRankOne (dual : LinVec → Bool) : Prop :=
    (∃ a b : Fin 4 → Bool, (∀ i k, dual (unitVec (aCoord i k)) = (a i && b k)) ∧
      (∀ k j, dual (unitVec (bCoord k j)) = false)) ∨
    (∃ a b : Fin 4 → Bool, (∀ k j, dual (unitVec (bCoord k j)) = (a k && b j)) ∧
      (∀ i k, dual (unitVec (aCoord i k)) = false))

/-- A rank-loss functional is one-sided rank one or gives five output pivots.
    A nonzero pivot entry reconstructs a rank-one side as an outer product
    when every minor using that entry vanishes. -/
theorem one_sided_rank_one_or_pivots (dual : LinVec → Bool) (hz : dual vZero = false)
    (hn : ∃ u, dual (unitVec u) = true) :
    OneSidedRankOne dual ∨
    (∃ (obs : Fin 5 → LinVec → Bool) (row col : Fin 5 → Fin 4),
      (∀ t, obs t vZero = false) ∧
      (∀ t x y, obs t (vAdd x y) = bxor (obs t x) (obs t y)) ∧
      (∀ j t, obs t (contract dual (cOut (row j) (col j))) = (j == t))) := by
  classical
  unfold OneSidedRankOne
  by_cases hA : ∃ i k, dual (unitVec (aCoord i k)) = true
  · obtain ⟨i,k,ha⟩ := hA
    by_cases hB : ∃ l j, dual (unitVec (bCoord l j)) = true
    · obtain ⟨l,j,hb⟩ := hB
      exact Or.inr (mixed_pivots dual hz i k l j ha hb)
    by_cases allMinors : ∀ t l, dual (unitVec (aCoord t l)) =
        (dual (unitVec (aCoord t k)) && dual (unitVec (aCoord i l)))
    · exact Or.inl (Or.inl ⟨fun t => dual (unitVec (aCoord t k)),
        fun l => dual (unitVec (aCoord i l)), allMinors,
        fun l j => by
          cases e : dual (unitVec (bCoord l j))
          · rfl
          · exact False.elim (hB ⟨l,j,e⟩)⟩)
    · have hex : ∃ t l, dual (unitVec (aCoord t l)) ≠
          (dual (unitVec (aCoord t k)) && dual (unitVec (aCoord i l))) :=
        Classical.byContradiction (fun h => allMinors (fun t l =>
          Classical.byContradiction (fun he => h ⟨t,l,he⟩)))
      obtain ⟨t,l,hm⟩ := hex
      apply Or.inr (a_minor_pivots dual hz i t k l ha ?_)
      rw [Bool.and_comm]
      cases ha' : dual (unitVec (aCoord t l)) <;>
        cases hb' : (dual (unitVec (aCoord t k)) && dual (unitVec (aCoord i l))) <;> simp [ha',hb',bxor] at hm ⊢
  · obtain ⟨u,hu⟩ := hn
    have hv : 16 ≤ u.val := by
      apply Classical.byContradiction
      intro h
      let i : Fin 4 := ⟨u.val/4, by omega⟩
      let k : Fin 4 := ⟨u.val%4, by omega⟩
      have he : aCoord i k = u := Fin.ext (by simp [aCoord,i,k]; omega)
      exact hA ⟨i,k,he ▸ hu⟩
    let k : Fin 4 := ⟨(u.val-16)/4, by omega⟩
    let j : Fin 4 := ⟨(u.val-16)%4, by omega⟩
    have he : bCoord k j = u := Fin.ext (by simp [bCoord,k,j]; omega)
    have hb : dual (unitVec (bCoord k j)) = true := he ▸ hu
    by_cases allMinors : ∀ l t, dual (unitVec (bCoord l t)) =
        (dual (unitVec (bCoord l j)) && dual (unitVec (bCoord k t)))
    · exact Or.inl (Or.inr ⟨fun l => dual (unitVec (bCoord l j)),
        fun t => dual (unitVec (bCoord k t)), allMinors,
        fun i l => by
          cases e : dual (unitVec (aCoord i l))
          · rfl
          · exact False.elim (hA ⟨i,l,e⟩)⟩)
    · have hex : ∃ l t, dual (unitVec (bCoord l t)) ≠
          (dual (unitVec (bCoord l j)) && dual (unitVec (bCoord k t))) :=
        Classical.byContradiction (fun h => allMinors (fun l t =>
          Classical.byContradiction (fun he => h ⟨l,t,he⟩)))
      obtain ⟨l,t,hm⟩ := hex
      apply Or.inr (b_minor_pivots dual hz j t k l hb ?_)
      cases ha' : dual (unitVec (bCoord l t)) <;>
        cases hb' : (dual (unitVec (bCoord l j)) && dual (unitVec (bCoord k t))) <;> simp [ha',hb',bxor] at hm ⊢
/-- Every nonzero separator at a full pure-read cut followed by a rank loss
    must be one-sided rank one if the entire program has at most ten
    above-25 reads. This applies to copies and to repeated multiplications
    in the original trace. -/
theorem tight_cut_one_sided (p : Program) (pre tail : List Inst) (i : Inst)
    {m next f : Mem} {c cn cf : Nat}
    (hp : p.ops = pre ++ i :: tail)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (hn : ∃ u, dual (unitVec u) = true)
    (htight : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    OneSidedRankOne dual := by
  rcases one_sided_rank_one_or_pivots dual hz hn with h | ⟨obs,row,col,ho,ha,hpiv⟩
  · exact h
  · have := five_ports p 25 pre tail i hp hr hs ht hcol hfull
      dual hz hadd hkill obs row col ho ha hpiv
    omega

/-- The first full-to-deficient pure-read transition supplies a one-sided
    rank-one separator in any valid program with at most ten above-25 reads. -/
theorem tight_program_separator (p : Program) (hv : ValidMatmul4x4 p)
    (htight : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ (pre : List Inst) (i : Inst) (tail : List Inst) (m : Mem) (c : Nat)
      (next : Mem) (cn : Nat) (dual : LinVec → Bool),
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,cn) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∀ x ∈ pureReads next tail, dual x = false) ∧
      (∃ u, dual (unitVec u) = true) ∧
      dual vZero = false ∧
      (∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)) ∧
      OneSidedRankOne dual := by
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    RankLossBoundary.boundary p hv
  obtain ⟨d,hz,ha,hkill,hn⟩ := SuffixSeparator.separate_unit _ u hu
  exact ⟨pre,i,tail,m,c,next,cn,d,hp,hr,hs,hfull,hkill,⟨u,hn⟩,hz,ha,
    tight_cut_one_sided p pre tail i hp hr hs ht hcol hfull d hz ha hkill ⟨u,hn⟩ htight⟩
private def minor (a b c d : Bool) : Bool := bxor (a && d) (b && c)

private theorem detectable_pair {α : Type} (x y : α → Bool)
    (hx : ∃ i, x i = true) (hy : ∃ i, y i = true) (hne : x ≠ y) :
    ∃ i j, minor (x i) (y i) (x j) (y j) = true := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  cases hyi : y i
  · exact ⟨i,j,by simp [minor,hi,hyi,hj,bxor]⟩
  · have hex : ∃ j, x j ≠ y j :=
      Classical.byContradiction (fun h => hne (funext fun t =>
        Classical.byContradiction (fun ht => h ⟨t,ht⟩)))
    obtain ⟨j,hd⟩ := hex
    refine ⟨i,j,?_⟩
    cases hxj : x j <;> cases hyj : y j <;>
      simp [minor,hi,hyi,hxj,hyj,bxor] at hd ⊢

private theorem outer_sum_minor (a a' b b' c c' d d' : Bool) :
    minor (bxor (a && c) (b && d)) (bxor (a && c') (b && d'))
      (bxor (a' && c) (b' && d)) (bxor (a' && c') (b' && d')) =
      (minor a b a' b' && minor c d c' d') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    cases c <;> cases c' <;> cases d <;> cases d' <;> rfl

/-- If the sum of two nonzero rank-one matrix coefficients is rank at most
    one, their outer products must share a factor. -/
theorem shared_factor_of_rank_one_sum {α β : Type}
    (a u : α → Bool) (b v : β → Bool)
    (ha : ∃ i, a i = true) (hu : ∃ i, u i = true)
    (hb : ∃ k, b k = true) (hv : ∃ k, v k = true)
    (hs : ∃ r : α → Bool, ∃ s : β → Bool,
      ∀ i k, bxor (a i && b k) (u i && v k) = (r i && s k)) :
    a = u ∨ b = v := by
  by_cases h : a = u
  · exact Or.inl h
  refine Or.inr (Classical.byContradiction ?_)
  intro hn
  obtain ⟨i,j,hij⟩ := detectable_pair a u ha hu h
  obtain ⟨k,l,hkl⟩ := detectable_pair b v hb hv hn
  obtain ⟨r,s,hrs⟩ := hs
  have hminor := outer_sum_minor (a i) (a j) (u i) (u j) (b k) (b l) (v k) (v l)
  rw [hrs i k, hrs i l, hrs j k, hrs j l, hij, hkl] at hminor
  have hz (x y z w : Bool) : minor (x && z) (x && w) (y && z) (y && w) = false := by
    cases x <;> cases y <;> cases z <;> cases w <;> rfl
  rw [hz] at hminor
  contradiction
end Matmul4x4.Proofs.WideProducerCut
