import Matmul4x4.Proofs.PivotObservation

namespace Matmul4x4.Proofs.PivotArrival

open Spec Algebra Pigeonhole SpaceTime TierDecomp CutwidthM1 LoomisWhitney
open DependencyPaths SuffixTrace RankLossPivots RankLossGates

def column (dual : LinVec → Bool) (u : Fin 32) (q : QuadForm) : Bool :=
  dual (iota q u)

private def observe (dual : LinVec → Bool) (u : Fin 32) (other : Option (Fin 32))
    (q : QuadForm) : Bool :=
  bxor (column dual u q) ((other.map fun v => column dual v q).getD false)

private theorem observe_add (dual : LinVec → Bool)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (u : Fin 32) (other : Option (Fin 32)) (q r : QuadForm) :
    observe dual u other (qAdd q r) =
      bxor (observe dual u other q) (observe dual u other r) := by
  have column_add (k : Fin 32) :
      column dual k (qAdd q r) = bxor (column dual k q) (column dual k r) :=
    ha _ _
  cases other with
  | none => simp [observe, column_add, bxor_false]
  | some v =>
    simp only [observe, Option.map_some, Option.getD_some, column_add]
    cases column dual u q <;> cases column dual u r <;>
      cases column dual v q <;> cases column dual v r <;> rfl

private theorem column_wedge (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (k : Fin 32) (x y : LinVec) :
    column dual k (wedge x y) = bxor (x k && dual y) (y k && dual x) := by
  have scale (a : Bool) (z : LinVec) : dual (vScale a z) = (a && dual z) := by
    cases a
    · exact hz
    · rfl
  rw [column, iota_wedge, ha, scale, scale]

/-- A pure unit factor at the pivot forces an additional suffix read when its
coordinate is absent from the output contraction or repeats another column. -/
theorem unit_pivot_read (p : Program) (S : Nat)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ k, dual (unitVec k) = true)
    (u : Fin 32) (other : Option (Fin 32)) (different : other ≠ some u)
    (targets : ∀ i j : Fin 4, column dual u (cOut i j) =
        ((other.map fun v => column dual v (cOut i j)).getD false))
    {pre tail : List Inst} {d s t : Nat} {m next f : Mem} {c cn cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c (.mul d s t) = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (.mul d s t :: tail)) (unitVec k))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    {x y : Poly} (hx : memGet m s = some x) (hy : memGet m t = some y)
    (even : dual (unitVec u) = false)
    (factors : (lOfPoly x = unitVec u ∧ dual (lOfPoly y) = true) ∨
      (lOfPoly y = unitVec u ∧ dual (lOfPoly x) = true)) :
    36 - S ≤ countGt S (allSrcs (.mul d s t :: tail)) + exitReadsAbove S p := by
  apply PivotObservation.extra_pivot_suffix_read p S dual hz ha hne hr hs ht hcol hfull hkill
    (observe dual u other)
  · cases other <;> simp [observe, column, show ∀ k, iota qZero k = vZero from fun _ => rfl, hz, bxor_false]
  · exact observe_add dual ha u other
  · intro i j
    simp [observe, targets i j, bxor_self]
  · intro a b h₁ h₂
    cases other <;> simp [observe, column_wedge dual hz ha, h₁, h₂, bxor_false]
  · have hd := runOps_preserves_validDeg pre hr
      (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
    obtain ⟨x',y',z,hx',hy',hp,rfl⟩ := stepInst_mul_inv hs
    rw [hx, Option.some.injEq] at hx'
    rw [hy, Option.some.injEq] at hy'
    subst x'
    subst y'
    have quad := (polyMulChecked_props (hd s x hx) (hd t y hy) hp).2.2.1
    have atCoord (k : Fin 32) : column dual k (wedge (lOfPoly x) (lOfPoly y)) = unitVec u k := by
      rcases factors with ⟨unit, odd⟩ | ⟨unit, odd⟩
      · simp [column_wedge dual hz ha, unit, even, odd, bxor_false]
      · simp [column_wedge dual hz ha, unit, even, odd, false_bxor]
    simp only [instDst, memGet_memSet_eq, Option.getD_some, quad, observe, atCoord]
    cases other with
    | none => simp [unitVec, bxor_false]
    | some v =>
      have ne : v ≠ u := fun eq => different (congrArg some eq)
      simp [unitVec, beq_false_of_ne ne, bxor_false]


def left (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
def right (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem right_column :
    ∀ i j k l : Fin 4, ∀ x : Fin 32,
      iota (cOut i j) (right k l) x =
        (if j = l then unitVec (left i k) x else false) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem left_column :
    ∀ i j l k : Fin 4, ∀ x : Fin 32,
      iota (cOut i j) (left l k) x =
        (if i = l then unitVec (right k j) x else false) := by
  decide

/-- The contraction columns for an A-side rectangular separator vanish on
A and agree across every active inner index within a B column. -/
theorem left_rectangle_columns (dual : LinVec → Bool) (hz : dual vZero = false)
    (row inner : Fin 4 → Bool)
    (onLeft : ∀ i k, dual (unitVec (left i k)) = (row i && inner k))
    (onRight : ∀ k j, dual (unitVec (right k j)) = false)
    (i j l k : Fin 4) :
    column dual (left l k) (cOut i j) = false ∧
    column dual (right k l) (cOut i j) = (decide (j = l) && row i && inner k) := by
  change dual (fun _ => false) = false at hz
  have lcol := funext (left_column i j l k)
  have rcol := funext (right_column i j k l)
  constructor
  · unfold column
    rw [lcol]
    by_cases h : i = l <;> simp [h, onRight, hz]
  · unfold column
    rw [rcol]
    by_cases h : j = l <;> simp [h, onLeft, hz]

/-- The contraction columns for a B-side rectangular separator vanish on
B and agree across every active inner index within an A row. -/
theorem right_rectangle_columns (dual : LinVec → Bool) (hz : dual vZero = false)
    (inner col : Fin 4 → Bool)
    (onLeft : ∀ i k, dual (unitVec (left i k)) = false)
    (onRight : ∀ k j, dual (unitVec (right k j)) = (inner k && col j))
    (i j l k : Fin 4) :
    column dual (right k l) (cOut i j) = false ∧
    column dual (left l k) (cOut i j) = (decide (i = l) && (inner k && col j)) := by
  change dual (fun _ => false) = false at hz
  have lcol := funext (left_column i j l k)
  have rcol := funext (right_column i j k l)
  constructor
  · unfold column
    rw [rcol]
    by_cases h : j = l <;> simp [h, onLeft, hz]
  · unfold column
    rw [lcol]
    by_cases h : i = l <;> simp [h, onRight, hz]


private theorem input_index (u : Fin 32) :
    (∃ i k, u = left i k) ∨ (∃ k j, u = right k j) := by
  by_cases h : u.val < 16
  · left
    refine ⟨⟨u.val / 4, by omega⟩, ⟨u.val % 4, by omega⟩, Fin.ext ?_⟩
    simp [left]
    omega
  · right
    refine ⟨⟨(u.val - 16) / 4, by omega⟩, ⟨(u.val - 16) % 4, by omega⟩, Fin.ext ?_⟩
    simp [right]
    omega

private theorem different_inner {k k' l : Fin 4} (h : k' ≠ k) :
    right k' l ≠ right k l ∧ left l k' ≠ left l k := by
  have ne : k'.val ≠ k.val := fun eq => h (Fin.ext eq)
  constructor <;> intro eq <;> have he := congrArg Fin.val eq <;>
    simp only [left, right] at he <;> omega

private theorem other_active (inner : Fin 4 → Bool)
    (wide : ∃ a b, a ≠ b ∧ inner a = true ∧ inner b = true) (k : Fin 4) :
    ∃ k', k' ≠ k ∧ inner k' = true := by
  obtain ⟨a,b,ne,ha,hb⟩ := wide
  by_cases h : a = k
  · subst k
    exact ⟨b, Ne.symm ne, hb⟩
  · exact ⟨a, h, ha⟩

/-- Every column for a wide A-side separator is zero or coincides with
another column across all sixteen output contractions. -/
theorem wide_left_observer (dual : LinVec → Bool) (hz : dual vZero = false)
    (row inner : Fin 4 → Bool)
    (onLeft : ∀ i k, dual (unitVec (left i k)) = (row i && inner k))
    (onRight : ∀ k j, dual (unitVec (right k j)) = false)
    (wide : ∃ a b, a ≠ b ∧ inner a = true ∧ inner b = true) (u : Fin 32) :
    ∃ other : Option (Fin 32), other ≠ some u ∧
      ∀ i j : Fin 4, column dual u (cOut i j) =
        ((other.map fun v => column dual v (cOut i j)).getD false) := by
  have cols := left_rectangle_columns dual hz row inner onLeft onRight
  rcases input_index u with ⟨l,k,rfl⟩ | ⟨k,l,rfl⟩
  · exact ⟨none, by simp, fun i j => (cols i j l k).1⟩
  · cases hk : inner k with
    | false =>
      refine ⟨none, by simp, fun i j => ?_⟩
      simp [(cols i j l k).2, hk]
    | true =>
      obtain ⟨k',ne,hk'⟩ := other_active inner wide k
      refine ⟨some (right k' l), by simpa using (different_inner (l := l) ne).1, fun i j => ?_⟩
      simp [(cols i j l k).2, (cols i j l k').2, hk, hk']

/-- Every column for a wide B-side separator is zero or coincides with
another column across all sixteen output contractions. -/
theorem wide_right_observer (dual : LinVec → Bool) (hz : dual vZero = false)
    (inner col : Fin 4 → Bool)
    (onLeft : ∀ i k, dual (unitVec (left i k)) = false)
    (onRight : ∀ k j, dual (unitVec (right k j)) = (inner k && col j))
    (wide : ∃ a b, a ≠ b ∧ inner a = true ∧ inner b = true) (u : Fin 32) :
    ∃ other : Option (Fin 32), other ≠ some u ∧
      ∀ i j : Fin 4, column dual u (cOut i j) =
        ((other.map fun v => column dual v (cOut i j)).getD false) := by
  have cols := right_rectangle_columns dual hz inner col onLeft onRight
  rcases input_index u with ⟨l,k,rfl⟩ | ⟨k,l,rfl⟩
  · cases hk : inner k with
    | false =>
      refine ⟨none, by simp, fun i j => ?_⟩
      simp [(cols i j l k).2, hk]
    | true =>
      obtain ⟨k',ne,hk'⟩ := other_active inner wide k
      refine ⟨some (left l k'), by simpa using (different_inner (l := l) ne).2, fun i j => ?_⟩
      simp [(cols i j l k).2, (cols i j l k').2, hk, hk']
  · exact ⟨none, by simp, fun i j => (cols i j l k).1⟩


private theorem unread_hit_zero (a : Nat) (written ss : List Nat) (quiet : a ∉ ss) :
    unwAddrHits a written ss = 0 := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    have ne : s ≠ a := fun eq => quiet (by simp [eq])
    have restQuiet : a ∉ rest := fun h => quiet (List.Mem.tail _ h)
    simp [unwAddrHits, sumList, b2n, ne] at ih ⊢
    exact ih restQuiet

private theorem unread_prefix_hits (a : Nat) (past tail : List Inst)
    {initial m : Mem} {c cm : Nat} (run : runOps initial c past = some (m,cm))
    (quiet : a ∉ allSrcs past) (written : List Nat) :
    ∃ seen,
      traceUnwNonMulHits a initial written (past ++ tail) =
        traceUnwNonMulHits a m seen tail ∧
      traceUnwMulHits a initial written (past ++ tail) =
        traceUnwMulHits a m seen tail := by
  induction past generalizing initial c written with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨written, rfl, rfl⟩
  | cons i rest ih =>
    simp only [allSrcs, List.mem_append, not_or] at quiet
    simp only [runOps] at run
    cases hs : stepInst initial c i with
    | none => simp [hs] at run
    | some result =>
      obtain ⟨next, cost⟩ := result
      rw [hs] at run
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨seen, nonmul, mul⟩ := ih run quiet.2 (instDst i :: written)
      refine ⟨seen, ?_, ?_⟩
      · simpa only [List.cons_append, traceUnwNonMulHits, hs0,
          unread_hit_zero a written (instSrcs i) quiet.1, ite_self, Nat.zero_add] using nonmul
      · simpa only [List.cons_append, traceUnwMulHits, hs0,
          unread_hit_zero a written (instSrcs i) quiet.1, ite_self, Nat.zero_add] using mul

open FourUse

/-- A first original read in the multiplication is followed by a pure read of
that original before its first overwrite. The pivot alone offers only two
multiplication ports, whereas the original needs four or a nonmul use. -/
theorem first_mul_later_pure (p : Program) (hv : ValidMatmul4x4 p) (u : Fin 32)
    {past tail : List Inst} {d s t : Nat} {m next f : Mem} {c cn cf : Nat}
    (split : p.ops = past ++ .mul d s t :: tail)
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (step : stepInst m c (.mul d s t) = some (next,cn))
    (finish : runOps next cn tail = some (f,cf))
    (collect : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (quiet : nthDef 0 p.inputs u.val ∉ allSrcs past) :
    (∃ v, memGet m (nthDef 0 p.inputs u.val) = some v ∧ lOfPoly v = unitVec u) ∧
      unitVec u ∈ pureReads next tail := by
  classical
  obtain ⟨len, _, nodup, _, _, total, collectTotal⟩ := unpack_valid p hv
  let a := nthDef 0 p.inputs u.val
  let initial := p.inputs.zip (symbolicInputs 4)
  have after : runOps m c (.mul d s t :: tail) = some (f,cf) := by
    simpa only [runOps, step] using finish
  have ulen : u.val < p.inputs.length := by rw [len]; exact u.isLt
  have elen : p.inputs.length = (symbolicInputs 4).length := by rw [len]; rfl
  obtain ⟨v, original⟩ := memGet_zip_of_mem_keys (vs := symbolicInputs 4) elen
    (nthDef_mem 0 p.inputs u.val ulen)
  obtain ⟨j,hj,haddr,hval⟩ := memGet_zip_index elen original
  have eq := nthDef_inj_of_noDup 0 p.inputs nodup j u.val hj ulen haddr
  subst j
  have lin : lOfPoly v = unitVec u := by
    funext k
    rw [← hval, lOfPoly_symbolicInputs4 u.isLt k]
    change (u.val == k.val) = (k.val == u.val)
    exact BEq.comm
  have unread : u ∈ unreadIdxs p.inputs past := by simp [unreadIdxs, mem_finList, quiet]
  obtain ⟨unwritten, _, _⟩ := unread_isolation_at_tau p past (.mul d s t :: tail)
    len run after collect unread
  have atCut : memGet m a = some v := (runOps_not_dst_eq past run unwritten).trans original
  refine ⟨⟨v, atCut, lin⟩, ?_⟩
  obtain ⟨seen, nonmul, mul⟩ :=
    unread_prefix_hits a past (.mul d s t :: tail) run quiet []
  have four := unw_input_4read p len total collectTotal u
  change 4 ≤ 4 * traceUnwNonMulHits a initial [] p.ops +
    traceUnwMulHits a initial [] p.ops at four
  rw [split, nonmul, mul] at four
  obtain ⟨_, step0⟩ := stepInst_zero_of_some step
  simp only [traceUnwNonMulHits, traceUnwMulHits, step0, isMulInst, ite_true, Nat.zero_add] at four
  have atMostTwo : unwAddrHits a seen [s,t] ≤ 2 := by
    unfold unwAddrHits
    simp only [sumList]
    unfold b2n
    split <;> split <;> omega
  rw [← lin]
  apply RankLossBoundary.pure_mem_of_unwritten a v
    (initMem_validDeg_and_qZero p.inputs _ _ original).2 tail (d :: seen) finish
  · intro fresh
    have ne : a ≠ d := fun eq => fresh (by simp [eq])
    exact (stepInst_other_eq step ne).trans atCut
  · change 0 < traceUnwNonMulHits a next (d :: seen) tail +
      traceUnwMulHits a next (d :: seen) tail
    change 4 ≤ 4 * traceUnwNonMulHits a next (d :: seen) tail +
      (unwAddrHits a seen [s,t] + traceUnwMulHits a next (d :: seen) tail) at four
    omega


/-- A first-read original at the rank-loss multiplication cannot be in a
zero or repeated contraction column under the ten-read equality case. -/
theorem first_mul_observer_read (p : Program) (hv : ValidMatmul4x4 p)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ k, dual (unitVec k) = true)
    (u : Fin 32) (other : Option (Fin 32)) (different : other ≠ some u)
    (targets : ∀ i j : Fin 4, column dual u (cOut i j) =
        ((other.map fun v => column dual v (cOut i j)).getD false))
    {past tail : List Inst} {d s t : Nat} {m next f : Mem} {c cn cf : Nat}
    (split : p.ops = past ++ .mul d s t :: tail)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 past = some (m,c))
    (hs : stepInst m c (.mul d s t) = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (.mul d s t :: tail)) (unitVec k))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (quiet : nthDef 0 p.inputs u.val ∉ allSrcs past)
    (reads : nthDef 0 p.inputs u.val ∈ instSrcs (.mul d s t)) :
    11 ≤ countGt 25 (allSrcs (.mul d s t :: tail)) + exitReadsAbove 25 p := by
  obtain ⟨⟨v,hvAt,lin⟩, later⟩ := first_mul_later_pure p hv u split hr hs ht hcol quiet
  have even := hkill _ later
  obtain ⟨x,y,z,hx,hy,hprod,hnext⟩ := stepInst_mul_inv hs
  have someOdd : dual (lOfPoly x) = true ∨ dual (lOfPoly y) = true := by
    apply Classical.byContradiction
    intro noOdd
    simp only [not_or, Bool.not_eq_true] at noOdd
    obtain ⟨k, hk⟩ := hne
    obtain ⟨mask, _, eq⟩ := hfull k
    have allKilled : ∀ w ∈ pureReads m (.mul d s t :: tail), dual w = false := by
      intro w hw
      rw [pureReads_cons hs, List.mem_append] at hw
      rcases hw with hd | hd
      · obtain ⟨a,input,src,mem,_,rfl⟩ := stepPure_iff.mp hd
        simp [instSrcs] at src
        rcases src with rfl | rfl
        · exact (Option.some.inj (mem.symm.trans hx)) ▸ noOdd.1
        · exact (Option.some.inj (mem.symm.trans hy)) ▸ noOdd.2
      · exact hkill _ hd
    have dead := eval_comb_false_of_all_false linXorMod _ dual hz ha allKilled mask
    rw [eq, hk] at dead
    contradiction
  have factors : (lOfPoly x = unitVec u ∧ dual (lOfPoly y) = true) ∨
      (lOfPoly y = unitVec u ∧ dual (lOfPoly x) = true) := by
    simp [instSrcs] at reads
    rcases reads with home | home
    · have eq : lOfPoly x = unitVec u := by rw [home] at hvAt; rw [Option.some.inj (hx.symm.trans hvAt), lin]
      refine Or.inl ⟨eq, someOdd.resolve_left ?_⟩
      simp [eq, even]
    · have eq : lOfPoly y = unitVec u := by rw [home] at hvAt; rw [Option.some.inj (hy.symm.trans hvAt), lin]
      refine Or.inr ⟨eq, someOdd.resolve_right ?_⟩
      simp [eq, even]
  exact unit_pivot_read p 25 dual hz ha hne u other different targets hr hs ht hcol
    hfull hkill hx hy even factors


/-- With at most ten suffix reads above address 25, a wide rectangular
separator on either matrix rules out first original reads at the pivot. -/
theorem wide_separator_no_arrival (p : Program) (hv : ValidMatmul4x4 p)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ k, dual (unitVec k) = true)
    (outer inner : Fin 4 → Bool)
    (rectangle :
      ((∀ i k, dual (unitVec (left i k)) = (outer i && inner k)) ∧
        (∀ k j, dual (unitVec (right k j)) = false)) ∨
      ((∀ i k, dual (unitVec (left i k)) = false) ∧
        (∀ k j, dual (unitVec (right k j)) = (inner k && outer j))))
    (wide : ∃ a b, a ≠ b ∧ inner a = true ∧ inner b = true)
    {past tail : List Inst} {d s t : Nat} {m next f : Mem} {c cn cf : Nat}
    (split : p.ops = past ++ .mul d s t :: tail)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 past = some (m,c))
    (hs : stepInst m c (.mul d s t) = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (.mul d s t :: tail)) (unitVec k))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (budget : countGt 25 (allSrcs (.mul d s t :: tail)) + exitReadsAbove 25 p ≤ 10)
    (u : Fin 32) (reads : nthDef 0 p.inputs u.val ∈ instSrcs (.mul d s t)) :
    nthDef 0 p.inputs u.val ∈ allSrcs past := by
  classical
  apply Classical.byContradiction
  intro quiet
  have observer := rectangle.elim
    (fun h => wide_left_observer dual hz outer inner h.1 h.2 wide u)
    (fun h => wide_right_observer dual hz inner outer h.1 h.2 wide u)
  obtain ⟨other,different,targets⟩ := observer
  have eleven := first_mul_observer_read p hv dual hz ha hne u other different targets
    split hr hs ht hcol hfull hkill quiet reads
  omega

end Matmul4x4.Proofs.PivotArrival
